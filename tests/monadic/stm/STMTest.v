(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
From Corelib Require Import PrimInt63.
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.NatInt Monads.ITree.
From Crane Require Monads.STM.

From Stdlib Require Import List Arith.

Import ListNotations.
Set Implicit Arguments.
Set Primitive Projections.

Module STMTest.

(** TVars at index [0] hold numbers, at index [1] lists of numbers. *)
Notation V := (fun i : nat => match i return Type with 0 => nat | S _ => list nat end).
(** The events of a transaction. *)
Notation stmE := (STM.stmE nat V).
(** The events of a program: running transactions. *)
Notation stmIO := (STM.runStmE nat V).

(* A guarded read that retries if a predicate fails *)
Definition readOrRetry {W : nat -> Type} {i : nat} (tv : STM.tvar (W i)) (ok : W i -> bool)
  : itree (STM.stmE nat W) (W i) :=
  x <- STM.read_tvar tv ;;
  if ok x then Ret x else STM.retry.
Crane Extraction Implicit readOrRetry [i].

(* === Tests === *)

(* 1) Basic: test creating a TVar, reading and writing *)
Definition basic_read (x : nat) : itree stmIO nat :=
  c <- STM.atomically (STM.new_tvar 0 x) ;;
  STM.atomically (STM.read_tvar c).

Definition basic_write (x : nat) : itree stmIO nat :=
  c <- STM.atomically (STM.new_tvar 0 0) ;;
  STM.atomically (STM.write_tvar c x) ;;
  STM.atomically (STM.read_tvar c).

(* 2) Increment test: testing reading and writing in one transaction *)
Definition increment (x : nat) : itree stmIO nat :=
  c <- STM.atomically (STM.new_tvar 0 x) ;;
  STM.atomically (STM.modify_tvar c S) ;;
  STM.atomically (STM.read_tvar c).

(* 3) Test that a transaction can read its own writes *)
Definition write_read (x : nat) : itree stmIO nat :=
  c <- STM.atomically (STM.new_tvar 0 0) ;;
  STM.atomically (
    STM.write_tvar c x ;;
    STM.read_tvar c
  ).

(* 4) A small queue modeled as list nat inside a TVar *)

(* push at tail *)
Definition stm_enqueue (q : STM.tvar (V 1)) (x : nat) : itree stmE unit :=
  xs <- STM.read_tvar q ;;
  STM.write_tvar q (xs ++ [x]).

(* pop from head; retry if empty *)
Definition stm_dequeue (q : STM.tvar (V 1)) : itree stmE nat :=
  xs <- STM.read_tvar q ;;
  match xs with
  | []      => STM.retry
  | y :: ys => STM.write_tvar q ys ;; Ret y
  end.

(* tryDequeue with default, using or_else to avoid blocking *)
Definition stm_tryDequeue (q : STM.tvar (V 1)) (dflt : nat) : itree stmE nat :=
  STM.or_else (stm_dequeue q) (Ret dflt).

(* smoke test: enqueue then dequeue must return the enqueued element *)
Definition io_queue_roundtrip (x y : nat) : itree stmIO nat :=
  q <- STM.atomically (STM.new_tvar 1 []) ;;
  STM.atomically (stm_enqueue q x ;; stm_enqueue q y) ;;
  STM.atomically (stm_dequeue q).

(* 5) or_else + retry behavior *)
(* First branch retries on empty; second returns a constant 42 *)
Definition stm_orElse_retry_example (_ : unit) : itree stmE nat :=
  q <- STM.new_tvar 1 [] ;;
  STM.or_else (stm_dequeue q) (Ret 42).

Definition io_orElse_retry_example : itree stmIO nat :=
  STM.atomically (stm_orElse_retry_example tt).

End STMTest.

Crane Extraction "stm" STMTest.
