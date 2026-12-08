(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Concurrent hash table built on [Monads.STM], polymorphic in its
   [STM.TVars].

   Flavor-independent implementation: buckets are a list of TVars of the
   one value type [const_type], the hash a [nat], and [mk_buckets_length]
   proves the bucket count. [Examples.ConcurrentHashTable] is the version over a
   vector of buckets that the STM hash map tests extract.
*)
From Stdlib Require Import List Bool Nat.
From Crane Require Extraction.
From Crane Require Import Monads.ITree Monads.IODefs.
From Crane Require Monads.STM.
From Crane Require Import Utils.WithPost.
From ITree Require Import Eq Props.HasPost.

Import ListNotations.
Set Implicit Arguments.

(*
Axiom nat_of_int : int -> nat.
#[export] Instance nat_of_int_mapping : OperationMapping (Ref nat_of_int) :=
  pure [] ["i"%pstring] (wrap Crane.Cpp.U32 (Crane.Cpp.Arg "i"%pstring)).
*)

Module CHT.

Section key_val.

Context {R : STM.TVars} {K V : Type}.

(** Every bucket holds an association list, at the one code [0]. *)
Definition const_type : nat -> Type :=
  fun _ => list (K * V).

(** A bucket: a TVar holding an association list. *)
#[local] Abbreviation bucket := (STM.tvar (list (K * V))).
#[local] Abbreviation stmE := (STM.stmE R const_type).



(** The value of the first pair whose key is [eqb]-equal to [k]. *)
Fixpoint assoc_lookup (eqb : K -> K -> bool) (k : K) (xs : list (K * V))
  : option V :=
  match xs with
  | [] => None
  | (k', v) :: tl => if eqb k k' then Some v else assoc_lookup eqb k tl
  end.

(** Replace the first binding of [k] in place, or append one. *)
Fixpoint assoc_insert_or_replace
         (eqb : K -> K -> bool) (k : K) (v : V) (xs : list (K * V))
  : list (K * V) :=
  match xs with
  | [] => [(k, v)]
  | (k', v') :: tl =>
      if eqb k k' then (k, v) :: tl
      else (k', v') :: assoc_insert_or_replace eqb k v tl
  end.

(** Remove the first binding of [k], returning its value and the rest. *)
Fixpoint assoc_remove
         (eqb : K -> K -> bool) (k : K) (xs : list (K * V))
  : (option V * list (K * V)) :=
  match xs with
  | [] => (None, xs)
  | (k', v') :: tl =>
      if eqb k k'
      then (Some v', tl)
      else let q := assoc_remove eqb k tl in (fst q, (k', v') :: (snd q))
  end.

(** A hash table: transactional buckets, each an association list, a
    fallback bucket, and the key equality and hash it was built with. *)
Record CHT := {
  cht_eqb     : K -> K -> bool;
  cht_hash    : K -> nat;
  cht_buckets : list (bucket);
  cht_fallback : bucket;
}.

(** The bucket of [k]: its hash modulo the bucket count, total through
    the fallback. *)
Definition bucket_of (t : CHT) (k : K)
  :  bucket :=
  let i := modulo (t.(cht_hash) k) (length t.(cht_buckets)) in
  nth i t.(cht_buckets) t.(cht_fallback).

Section STM.

(** The value bound to [k]. *)
Definition stm_get (t : CHT) (k : K) : itree stmE (option V) :=
  let b := bucket_of t k in
  xs <- STM.read_tvar b ;;
  Ret (assoc_lookup t.(cht_eqb) k xs).

(** Bind [k] to [v], replacing any old binding. *)
Definition stm_put (t : CHT) (k : K) (v : V) : itree stmE unit :=
  let b := bucket_of t k in
  xs <- STM.read_tvar b ;;
  let xs' := assoc_insert_or_replace t.(cht_eqb) k v xs in
  STM.write_tvar b xs' ;;
  Ret tt.

(** Unbind [k], returning its old value; writes only if [k] was bound. *)
Definition stm_delete (t : CHT) (k : K) : itree stmE (option V) :=
  let b := bucket_of t k in
  xs <- STM.read_tvar b ;;
  let p := assoc_remove t.(cht_eqb) k xs in
  match fst p with
  | None => Ret (fst p)
  | _ =>
    STM.write_tvar b (snd p) ;;
    Ret (fst p)
  end.

(** Rebind [k] to [f] of its old value, returning the new one. *)
Definition stm_update
           (t : CHT) (k : K) (f : option V -> V) : itree stmE V :=
  let b := bucket_of t k in
  xs <- STM.read_tvar b ;;
  let ov := assoc_lookup t.(cht_eqb) k xs in
  let v  := f ov in
  let xs' := assoc_insert_or_replace t.(cht_eqb) k v xs in
  STM.write_tvar b xs' ;;
  Ret v.

(** [k]'s value, or [dflt] where it is unbound. *)
Definition stm_get_or (t : CHT) (k : K) (dflt : V) : itree stmE V :=
  v <- stm_get t k ;;
  match v with
  | Some x => Ret x
  | None => Ret dflt
  end.

(*
Definition max : int -> int -> int := fun a b =>
  if ltb a b then b else a.
*)

End STM.

#[local] Abbreviation runStmE := (STM.runStmE R const_type).

(** Running transactions and IO events: building a table needs both. *)
Definition runStmIOE := runStmE +' ioE.

(** [num] fresh empty buckets. *)
Definition mk_buckets (num : nat) : itree runStmIOE (list (bucket)) :=
  (fix f buckets n :=
    match n with
    | 0 => Ret buckets
    | S n' =>
        b <- STM.atomically (STM.new_tvar []) ;;
        f (b :: buckets) n'
    end) [] num.

(** [mk_buckets n] makes exactly [n] buckets. *)
Lemma mk_buckets_length : forall n, has_post (mk_buckets n) (fun buckets => length buckets = n).
Proof.
  intros.
  unfold mk_buckets.
  apply has_post_subrel with (P := fun buckets => length buckets = n + length ([] : list (bucket))).
  { intros. rewrite plus_n_O. apply H. }
  generalize ([] : list (bucket)).
  induction n.
  - intros. apply eutt_Ret. reflexivity.
  - intros.
    apply has_post_bind_weak.
    intros.
    cbn. rewrite plus_n_Sm.
    apply IHn.
Qed.

(** A table with [max requested 1] buckets, storing [eqb] and [hash]. *)
Definition new_hash
           (eqb : K -> K -> bool) (hash : K -> nat) (requested : nat)
  : itree runStmIOE CHT :=
  let n := max requested 1 in
  buckets <- mk_buckets (n - 1) ;;
  fallback <- STM.atomically (STM.new_tvar []) ;;
  Ret {| cht_eqb := eqb; cht_hash := hash;
         cht_buckets := fallback :: buckets;
         cht_fallback := fallback |}.

(** [stm_put] as its own transaction. *)
Definition put  (t : CHT) (k : K) (v : V) : itree runStmIOE unit :=
  STM.atomically (stm_put t k v).

(** [stm_get] as its own transaction. *)
Definition get  (t : CHT) (k : K) : itree runStmIOE (option V) :=
  STM.atomically (stm_get t k).

(** [stm_delete] as its own transaction. *)
Definition hash_delete (t : CHT) (k : K) : itree runStmIOE (option V) :=
  STM.atomically (stm_delete t k).

(** [stm_update] as its own transaction. *)
Definition hash_update
           (t : CHT) (k : K) (f : option V -> V) : itree runStmIOE V :=
  STM.atomically (stm_update t k f).

(** [stm_get_or] as its own transaction. *)
Definition get_or (t : CHT) (k : K) (dflt : V) : itree runStmIOE V :=
  STM.atomically (stm_get_or t k dflt).

End key_val.

End CHT.
