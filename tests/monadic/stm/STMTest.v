(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
From Corelib Require Import PrimInt63.
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree.
From Crane Require Monad.ST Monad.STM.

From Stdlib Require Import List Arith.

Import ListNotations.
Set Implicit Arguments.
Set Primitive Projections.

Module STMTest.

(** TVars at code [0] hold numbers, at code [1] lists of numbers. *)
Notation V := (fun i : nat => match i return Type with 0 => nat | S _ => list nat end).

(** Numbers are stored at code [0]. *)
#[global] Instance code_nat : ST.Code V nat := {| ST.code := 0; ST.code_ok := eq_refl |}.
(** Lists of numbers are stored at code [1]. *)
#[global] Instance code_list : ST.Code V (list nat) := {| ST.code := 1; ST.code_ok := eq_refl |}.
(** Codes have no C++ ([ST.Code] is skipped), so neither do these. *)
Crane Extract Skip code_nat.
Crane Extract Skip code_list.

(** The programs are polymorphic in their TVars, as [STM.run] requires. *)
Section Programs.
Context {R : STM.TVars}.

(** The events of a transaction. *)
Notation stmE := (STM.stmE R V).
(** The events of a program: running transactions. *)
Notation stmIO := (STM.runStmE R V).

(** A TVar is abstract: it cannot be made from the number it is in the
    model, so no program forges one. *)
Fail Definition forge_tvar (n : nat) : STM.tvar nat := n.

(** Nor can it be taken apart. *)
Fail Definition match_tvar (x : STM.tvar nat) : nat :=
  match x with O => 0 | S n => n end.

(** Nor stored in a TVar as the number it is in the model. *)
Fail Definition store_tvar : itree stmIO nat :=
  c <- STM.atomically (STM.new_tvar 0) ;;
  STM.atomically (STM.write_tvar c c) ;;
  STM.atomically (STM.read_tvar c).

(* A guarded read that retries if a predicate fails *)
Definition read_or_retry {W : nat -> Type} {A : Type} `{ST.Code W A} (tv : STM.tvar A) (ok : A -> bool)
  : itree (STM.stmE R W) A :=
  x <- STM.read_tvar tv ;;
  if ok x then Ret x else STM.retry.

(* === Tests === *)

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
Definition stm_try_dequeue (q : STM.tvar (list nat)) (dflt : nat) : itree stmE nat :=
  STM.or_else (stm_dequeue q) (Ret dflt).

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

Definition io_or_else_retry_example : itree stmIO nat :=
  STM.atomically (stm_or_else_retry_example tt).

End Programs.

End STMTest.

Crane Extraction "stm" STMTest.
