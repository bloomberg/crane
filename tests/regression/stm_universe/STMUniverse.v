(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Justine Frank's STM tests over the TVars of her universe pattern (her
    [tests/monadic/stm/STMtest.v] on [justine/stm]), on the unified
    pattern: one transaction per step, the value types given by a small
    type universe [D] through [ST.Code] instances, the programs polymorphic
    in their [STM.TVars].  Code [0] holds [D Nat], every other code
    [D (List Nat)], which reduce to [nat] and [list nat] at the TVars'
    types: a value-indexed family defined by a fixpoint reduces at a closed
    index, skipped or not.  The same programs run in the reference model,
    [STM.run], by [vm_compute], and in C++.  Expected: 4, 5, 5, 6, 7. *)

From Corelib Require Import PrimInt63.
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.NatInt Monads.ITree.
From Crane Require Monads.ST Monads.STM.
From ITree Require Import Events.Exception.
From Crane Require Import Monads.Error.

From Stdlib Require Import List Arith.

Import ListNotations.
Set Implicit Arguments.
Set Primitive Projections.

Module STMUniverse.

(** The codes of the universe. *)
Inductive Ty :=
| Nat : Ty
| List : Ty -> Ty.

(** The type a code denotes. *)
Definition D : Ty -> Type :=
  fix _denote (t : Ty) :=
    match t with
    | Nat => nat
    | List t => list (_denote t)
    end.

Crane Extract Skip Ty.
Crane Extract Skip Ty_rect.
Crane Extract Skip Ty_rec.
Crane Extract Skip D.

(** The value types of the TVars: [D Nat] at code [0], [D (List Nat)]
    elsewhere. *)
Notation V := (fun i : nat => match i return Type with 0 => D Nat | S _ => D (List Nat) end).

(** Numbers, [D Nat], are stored at code [0]. *)
#[global] Instance code_nat : ST.Code V nat := {| ST.code := 0; ST.code_ok := eq_refl |}.
(** Lists of numbers, [D (List Nat)], are stored at code [1]. *)
#[global] Instance code_list : ST.Code V (list nat) := {| ST.code := 1; ST.code_ok := eq_refl |}.
Crane Extract Skip code_nat.
Crane Extract Skip code_list.

Section Programs.
Context {R : STM.TVars}.

(** The events of a transaction. *)
Notation stmE := (STM.stmE R V).
(** The events of a program: running transactions. *)
Notation stmIO := (STM.runStmE R V).

(* 1) Basic: test creating a TVar, reading and writing *)
Definition basic_read (x : nat) : itree stmIO nat :=
  c <- STM.atomically (STM.new_tvar x) ;;
  STM.atomically (STM.read_tvar c).

Definition basic_write (x : nat) : itree stmIO nat :=
  c <- STM.atomically (STM.new_tvar 0) ;;
  STM.atomically (STM.write_tvar c x) ;;
  STM.atomically (STM.read_tvar c).

(* 2) Increment test: testing reading and writing in one transaction *)
Definition increment (x : nat) : itree stmIO nat :=
  c <- STM.atomically (STM.new_tvar x) ;;
  STM.atomically (STM.modify_tvar c S) ;;
  STM.atomically (STM.read_tvar c).

(* 3) Test that a transaction can read its own writes *)
Definition write_read (x : nat) : itree stmIO nat :=
  c <- STM.atomically (STM.new_tvar 0) ;;
  STM.atomically (
    STM.write_tvar c x ;;
    STM.read_tvar c
  ).

(* 4) A small queue modeled as list nat inside a TVar *)

(* push at tail *)
Definition stm_enqueue (q : STM.tvar (list nat)) (x : nat) : itree stmE unit :=
  xs <- STM.read_tvar q ;;
  STM.write_tvar q (xs ++ [x]).

(* pop from head; retry if empty *)
Definition stm_dequeue (q : STM.tvar (list nat)) : itree stmE nat :=
  xs <- STM.read_tvar q ;;
  match xs with
  | []      => STM.retry
  | y :: ys => STM.write_tvar q ys ;; Ret y
  end.

(* try_dequeue with default, using or_else to avoid blocking *)
Definition stm_try_dequeue (q : STM.tvar (list nat)) : itree stmE (option nat) :=
  STM.or_else (v <- stm_dequeue q ;; Ret (Some v)) (Ret None).

(* smoke test: enqueue then dequeue must return the enqueued element *)
Definition io_queue_roundtrip (x y : nat) : itree stmIO nat :=
  q <- STM.atomically (STM.new_tvar (@nil nat)) ;;
  STM.atomically (stm_enqueue q x ;; stm_enqueue q y) ;;
  STM.atomically (stm_dequeue q).

(* 5) or_else + retry behavior *)
(* First branch retries on empty; second returns a constant 42 *)
Definition stm_or_else_retry_example (_ : unit) : itree stmE nat :=
  q <- STM.new_tvar (@nil nat) ;;
  STM.or_else (stm_dequeue q) (Ret 42).

End Programs.

End STMUniverse.

(** [p] run in the reference model, its failures in [exceptE Err]; [None]
    if it has not finished in 500 steps. *)
Definition in_model {A : Type} (p : forall R : STM.TVars, itree (STM.runStmE R STMUniverse.V) A)
  : option A :=
  match observe (burn 500 (STM.run (E := exceptE Err)
                             (fun R => translate (@inl1 _ (exceptE Err)) (p R)))) with
  | RetF a => Some a
  | _ => None
  end.

Example basic_read_model : in_model (fun R => STMUniverse.basic_read 4) = Some 4.
Proof. vm_compute. reflexivity. Qed.
Example basic_write_model : in_model (fun R => STMUniverse.basic_write 5) = Some 5.
Proof. vm_compute. reflexivity. Qed.
Example increment_model : in_model (fun R => STMUniverse.increment 4) = Some 5.
Proof. vm_compute. reflexivity. Qed.
Example write_read_model : in_model (fun R => STMUniverse.write_read 6) = Some 6.
Proof. vm_compute. reflexivity. Qed.
Example io_queue_roundtrip_model : in_model (fun R => STMUniverse.io_queue_roundtrip 7 8) = Some 7.
Proof. vm_compute. reflexivity. Qed.
Example try_dequeue_model :
  in_model (fun R => STM.atomically (q <- STM.new_tvar (@nil nat) ;; STMUniverse.stm_try_dequeue q)) = Some None.
Proof. vm_compute. reflexivity. Qed.

Crane Extraction "stm_universe" STMUniverse.
