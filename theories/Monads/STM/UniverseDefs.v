(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   STM effect definitions over a keyed [TVar] (the universe pattern).

   A [TVar V A] holds a value of type [V k] for a key [k], so a model can
   keep every variable in one heterogeneous map and compute with it; the
   STM models in this directory interpret these events. Extraction maps
   them to [stm_adapter.h], as [Monads.STM] maps [Monads.STMDefs].
*)
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Crane Require Import Monads.ITree.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

From ITree Require Import Basics.Basics.

Open Scope itree_scope.



(** A transactional variable numbered [n], holding a [V k]. *)
Variant TVar {K} (V : K -> Type) : Type -> Type :=
| mk_tvar : forall (n : nat) (k : K), TVar V (V k).



(** Transactional variable operations, meaningful only inside [atomically]. *)
Inductive tvarE {K : Type} (V : K -> Type) : Type -> Type :=
| NewTVar : forall (k : K), V k -> tvarE V (TVar V (V k))
| ReadTVar : forall {A}, TVar V A -> tvarE V A
| WriteTVar : forall {A}, TVar V A -> A -> tvarE V unit.

Arguments NewTVar {K} {V}.
Arguments ReadTVar {K} {V} {A}.
Arguments WriteTVar {K} {V} {A}.

(** [tvarE] events: the [stm_adapter.h] free functions on the current
    transaction; [NewTVar]'s key has no C++. *)
#[export] Instance tvarE_mapping {K} (V : K -> Type) (T : Type) : TypeMapping (tvarE V T) :=
  event_family ["stm_adapter.h"]
    [event (Ref (@NewTVar)) "stm::newTVar(%a1)";
     event (Ref (@ReadTVar)) "stm::readTVar(%a0)";
     event (Ref (@WriteTVar)) "stm::writeTVar(%a0, %a1)"].

(** [TVar] is [stm::TVar], a reference-counted handle, so copies share one
    variable; [mk_tvar] has no C++, a variable comes from [new_tvar]. *)
#[export] Instance TVar_mapping {K} (V : K -> Type) (A : Type) : TypeMapping (TVar V A) :=
  value_type ["stm_adapter.h"] (Apply "stm::TVar" [TypeArg (SourceType A)]) UnknownCopy.



(** Transaction control. *)
Inductive stmControlE : Type -> Type :=
(** Abandon the transaction and rerun it once a variable it read changes. *)
| Retry : stmControlE void.

(** [Retry] is [stm::retry], which throws to the enclosing [atomically]. *)
#[export] Instance stmControlE_mapping (T : Type) : TypeMapping (stmControlE T) :=
  event_family []
    [event (Ref (@Retry)) "stm::retry()"].

(** The events of a transaction body. Only a Rocq abbreviation, never emitted. *)
Definition stmE {K} (V : K -> Type) : Type -> Type := stmControlE +' tvarE V.
Crane Extract Skip stmE.

(** Block the transaction until something it read changes. *)
Definition retry {K} {V : K -> Type} {A} : itree (stmE V) A :=
  trigger (inl1 Retry) >>= fun (x : void) => match x with end.

(* not entirely sure why this is required *)
(*
#[global] Instance tvarE_sub_stmE {K} (V : K -> Type) : tvarE V -< stmE V := inr1.
#[global] Instance stmControlE_sub_stmE {K} (V : K -> Type) : stmControlE -< stmE V := inl1.
Crane Extract Skip tvarE_sub_stmE.
Crane Extract Skip stmControlE_sub_stmE.
*)



(** Running a transaction as one atomic step. *)
Variant runStmE {K} (V : K -> Type) : Type -> Type :=
| Atomically : forall {A} (t : itree (stmE V) A), runStmE V A.

Arguments Atomically {K} {V} {A} (t).

(** Run a transaction as one atomic step of the enclosing program. *)
Definition atomically {K} {V : K -> Type} {E} `{runStmE V -< E} {A} (t : itree (stmE V) A) : itree E A :=
  trigger (Atomically t).

(** [Atomically] is [stm::atomically] over a nullary lambda. *)
#[export] Instance runStmE_mapping {K} (V : K -> Type) (T : Type) : TypeMapping (runStmE V T) :=
  event_family []
    [event (Ref (@Atomically)) "stm::atomically([&] { return %a0; })"].



(*
Definition or_else {A} {K} {V : K -> Type} `{EqDec K eq} (t1 t2 : itree (stmControlE +' tvarE V) A) : itree (stmE V) A :=
  (cofix _or_else (m : halist (pkey K nat) (pkey_type V)) t :=
    match observe t with
    | RetF a =>
        commit_log V m ;;
        Ret a
    | TauF t => Tau (_or_else m t)
    | VisF (inr1 e) k => '(x, m) <- handle_tvar_log m e ;; Tau (_or_else m (k x))
    | VisF (inl1 Retry) _ => t2
    end) HMap.empty t1.
*)



(** A fresh variable at key [k], initialized to [a]. *)
Definition new_tvar {K V} (k : K) (a : V k) : itree (stmE V) (TVar V (V k)) := trigger (inr1 (NewTVar k a)).
(** The current value of [v] in this transaction. *)
Definition read_tvar {K} {V : K -> Type} {A} (v : TVar V A) : itree (stmE V) A := trigger (inr1 (ReadTVar v)).
(** Set [v] to [a] in this transaction. *)
Definition write_tvar {K} {V : K -> Type} {A} (v : TVar V A) (a : A) : itree (stmE V) unit := trigger (inr1 (WriteTVar v a)).

(** Proceed if [b] holds, else [retry]: a guard that waits for a condition. *)
Definition check {K} {V : K -> Type} (b : bool) : itree (stmE V) unit :=
  if b then Ret tt else retry.

(** Apply [f] to the value of [a] in place. *)
Definition modify_tvar {K} {V : K -> Type} {A : Type} (a : TVar V A) (f : A -> A) : itree (stmE V) unit :=
  val <- read_tvar a ;;
  write_tvar a (f val) ;;
  Ret tt.

(** [atomically] is [stm::atomically] over a nullary lambda; the adapter
    keeps the transaction in a thread-local, so reads and writes take none. *)
#[export] Instance atomically_mapping : OperationMapping (Ref (@atomically)) :=
  effect_cpp [] ["t"]
    (Expr "stm::atomically([&] { return %arg(t); })").
(* or_else: stm::orElse<A>(t1, t2), once or_else is defined. *)
(** [retry] is [stm::retry] at the expected result type. *)
#[export] Instance retry_mapping : OperationMapping (Ref (@retry)) :=
  effect_cpp [] []
    (Structured (Call "stm::retry" [TypeParameter "A"] [])).
(** The key only picks the value type: [new_tvar] takes no C++ argument for it. *)
Crane Extraction Implicit new_tvar [k].
(** [new_tvar] is [stm::newTVar] of the value, taking ownership of it. *)
#[export] Instance new_tvar_mapping : OperationMapping (Ref (@new_tvar)) :=
  effect_args [] (uses Take ["a"])
    (Structured (Call "stm::newTVar" [] [Arg "a"])).
