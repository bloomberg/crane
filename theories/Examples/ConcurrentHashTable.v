(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Concurrent hash table built on STM and vector effects.

   Flavor-independent implementation: import a flavour's vector mappings
   ([External.Vector] or [External.VectorBDE]) before extraction.  Every
   bucket is a TVar at index [0] of [Monads.STM], holding an association
   list; the vector of buckets never changes once built, so a bucket is
   picked outside the transaction that reads it.  The [CHT.max] function
   needs a flavor-specific operation mapping, an
   [OperationMapping (Ref CHT.max)] calling [std::max] or [bsl::max].
*)
From Stdlib Require Import List Bool.
From Crane Require Extraction.
From Crane Require Import Monads.ITree External.VectorDefs.
From Crane Require Monads.STM.
From Corelib Require Import PrimInt63.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.

Import ListNotations.
Set Implicit Arguments.

(** An [int] as a [nat], to recurse on a bucket count; it has no Rocq
    definition, only its C++ mapping. *)
Axiom nat_of_int : int -> nat.
(** [nat_of_int i] is [i] converted modulo 2^32 to [uint32_t]. *)
#[export] Instance nat_of_int_mapping : OperationMapping (Ref nat_of_int) :=
  pure [] ["i"%pstring] (wrap Crane.Cpp.U32 (Crane.Cpp.Arg "i"%pstring)).

Module CHT.

(** The value types of a table's TVars: every bucket holds an association
    list. *)
Notation bucket_type K V := (fun _ : nat => list (K * V)).
(** A bucket: a TVar at index [0]. *)
Notation bucket K V := (STM.tvar (T := nat) (list (K * V))).
(** The events of a transaction on a table's buckets. *)
Notation stmE K V := (STM.stmE nat (bucket_type K V)).

Open Scope int63.

(** The value of the first pair whose key is [eqb]-equal to [k]. *)
Fixpoint assoc_lookup {K V} (eqb : K -> K -> bool) (k : K) (xs : list (K * V))
  : option V :=
  match xs with
  | [] => None
  | (k', v) :: tl => if eqb k k' then Some v else assoc_lookup eqb k tl
  end.

(** Replace the first binding of [k] in place, or append one. *)
Fixpoint assoc_insert_or_replace {K V}
         (eqb : K -> K -> bool) (k : K) (v : V) (xs : list (K * V))
  : list (K * V) :=
  match xs with
  | [] => [(k, v)]
  | (k', v') :: tl =>
      if eqb k k' then (k, v) :: tl
      else (k', v') :: assoc_insert_or_replace eqb k v tl
  end.

(** Remove the first binding of [k], returning its value and the rest. *)
Fixpoint assoc_remove {K V}
         (eqb : K -> K -> bool) (k : K) (xs : list (K * V))
  : (option V * list (K * V)) :=
  match xs with
  | [] => (None, xs)
  | (k', v') :: tl =>
      if eqb k k'
      then (Some v', tl)
      else let q := assoc_remove eqb k tl in (fst q, (k', v') :: (snd q))
  end.

(** A hash table: a fixed vector of transactional buckets, each an
    association list, with the key equality and hash it was built with. *)
Record CHT (K V : Type) := {
  cht_eqb     : K -> K -> bool;
  cht_hash    : K -> int;
  cht_buckets : vector (bucket K V);
  cht_nbuckets: int;                         (* cached, >= 1 *)
  cht_fallback: bucket K V                   (* first bucket as a total fallback *)
}.

(** Vector events and running transactions: what a table's operations
    perform outside a transaction. *)
Definition chtE (K V : Type) : Type -> Type := vectorE +' STM.runStmE nat (bucket_type K V).
Crane Extract Skip chtE.

(** A table's operations perform vector events. *)
#[global] Instance vector_in_chtE {K V} : vectorE -< chtE K V := fun _ e => inl1 e.
(** A table's operations run transactions. *)
#[global] Instance run_in_chtE {K V} : STM.runStmE nat (bucket_type K V) -< chtE K V :=
  fun _ e => inr1 e.
Crane Extract Skip vector_in_chtE.
Crane Extract Skip run_in_chtE.

(** The bucket of [k]: its hash modulo the bucket count. *)
Definition bucket_of {K V} (t : CHT K V) (k : K) : itree (chtE K V) (bucket K V) :=
  let i := mod (t.(cht_hash) k) t.(cht_nbuckets) in
  get t.(cht_buckets) i.

Section STM.

(** The value bound to [k] in its bucket [b]. *)
Definition stm_get {K V} (t : CHT K V) (b : bucket K V) (k : K) : itree (stmE K V) (option V) :=
  xs <- STM.read_tvar (V := bucket_type K V) (idx := 0%nat) b ;;
  Ret (assoc_lookup t.(cht_eqb) k xs).

(** Bind [k] to [v] in its bucket [b], replacing any old binding. *)
Definition stm_put {K V} (t : CHT K V) (b : bucket K V) (k : K) (v : V) : itree (stmE K V) unit :=
  xs <- STM.read_tvar (V := bucket_type K V) (idx := 0%nat) b ;;
  let xs' := assoc_insert_or_replace t.(cht_eqb) k v xs in
  STM.write_tvar (V := bucket_type K V) (idx := 0%nat) b xs' ;;
  Ret tt.

(** Unbind [k] in its bucket [b], returning its old value; writes only if
    [k] was bound. *)
Definition stm_delete {K V} (t : CHT K V) (b : bucket K V) (k : K) : itree (stmE K V) (option V) :=
  xs <- STM.read_tvar (V := bucket_type K V) (idx := 0%nat) b ;;
  let p := assoc_remove t.(cht_eqb) k xs in
  match fst p with
  | None => Ret (fst p)
  | _ =>
    STM.write_tvar (V := bucket_type K V) (idx := 0%nat) b (snd p) ;;
    Ret (fst p)
  end.

(** Rebind [k] to [f] of its old value in its bucket [b], returning the
    new one. *)
Definition stm_update {K V}
           (t : CHT K V) (b : bucket K V) (k : K) (f : option V -> V) : itree (stmE K V) V :=
  xs <- STM.read_tvar (V := bucket_type K V) (idx := 0%nat) b ;;
  let ov := assoc_lookup t.(cht_eqb) k xs in
  let v  := f ov in
  let xs' := assoc_insert_or_replace t.(cht_eqb) k v xs in
  STM.write_tvar (V := bucket_type K V) (idx := 0%nat) b xs' ;;
  Ret v.

(** [k]'s value in its bucket [b], or [dflt] where it is unbound. *)
Definition stm_get_or {K V} (t : CHT K V) (b : bucket K V) (k : K) (dflt : V) : itree (stmE K V) V :=
  v <- stm_get t b k ;;
  match v with
  | Some x => Ret x
  | None => Ret dflt
  end.

(** The larger [int]; a flavour maps it to [std::max] or [bsl::max]. *)
Definition max : int -> int -> int := fun a b =>
  if ltb a b then b else a.

End STM.

(** A vector of [num] buckets, each a fresh empty TVar. *)
Definition mk_buckets {K V} (num : int) : itree (chtE K V) (vector (bucket K V)) :=
  buckets <- (empty_vector (bucket K V)) ;;
  (fix f n := match n with
  | 0 => Ret buckets
  | S n' =>
    b <- STM.atomically (STM.new_tvar (V := bucket_type K V) 0%nat []) ;;
    push buckets b ;;
    f n'
  end) (nat_of_int num).

(** A table with [max requested 1] buckets, storing [eqb] and [hash]. *)
Definition new_hash {K V}
           (eqb : K -> K -> bool) (hash : K -> int) (requested : int)
  : itree (chtE K V) (CHT K V) :=
  let n := max requested 1 in
  bs <- mk_buckets (K:=K) (V:=V) n ;;
  empt <- is_empty bs ;;
  if empt then
      fb <- STM.atomically (STM.new_tvar (V := bucket_type K V) 0%nat []) ;;
      v <- empty_vector (bucket K V) ;;
      push v fb ;;
      Ret {| cht_eqb := eqb; cht_hash := hash;
                cht_buckets := v; cht_nbuckets := 1; cht_fallback := fb |}
  else
    b <- get bs 0 ;;
    Ret {| cht_eqb := eqb; cht_hash := hash;
                cht_buckets := bs; cht_nbuckets := n; cht_fallback := b |}.

(** [stm_put] as its own transaction. *)
Definition put  {K V} (t : CHT K V) (k : K) (v : V) : itree (chtE K V) unit :=
  b <- bucket_of t k ;;
  STM.atomically (stm_put t b k v).

(** [stm_get] as its own transaction. *)
Definition get  {K V} (t : CHT K V) (k : K) : itree (chtE K V) (option V) :=
  b <- bucket_of t k ;;
  STM.atomically (stm_get t b k).

(** [stm_delete] as its own transaction. *)
Definition hash_delete {K V} (t : CHT K V) (k : K) : itree (chtE K V) (option V) :=
  b <- bucket_of t k ;;
  STM.atomically (stm_delete t b k).

(** [stm_update] as its own transaction. *)
Definition hash_update {K V}
           (t : CHT K V) (k : K) (f : option V -> V) : itree (chtE K V) V :=
  b <- bucket_of t k ;;
  STM.atomically (stm_update t b k f).

(** [stm_get_or] as its own transaction. *)
Definition get_or {K V} (t : CHT K V) (k : K) (dflt : V) : itree (chtE K V) V :=
  b <- bucket_of t k ;;
  STM.atomically (stm_get_or t b k dflt).

End CHT.
