(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
From Corelib Require Import PrimInt63.
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.NatInt Monads.ITree Monads.IO Monads.STMStd.

From Stdlib Require Import List Arith.

Import ListNotations.
Set Implicit Arguments.
Set Primitive Projections.

Module stmtest.

(* A guarded read that retries if a predicate fails *)
Definition readOrRetry {A} (tv : TVar A) (ok : A -> bool) : itree stmE A :=
  x <- read_tvar tv ;;
  if ok x then Ret x else retry.

(* === Tests === *)

(* 1) Basic: test creating a TVar, reading and writing *)
Definition basic_read (x : nat) : itree ioE nat :=
  c <- atomically (new_tvar x) ;;
  atomically (read_tvar c).

Definition basic_write (x : nat) : itree ioE nat :=
  c <- atomically (new_tvar 0) ;;
  atomically (write_tvar c x) ;;
  atomically (read_tvar c).

(* 2) Increment test: testing reading and writing in one transaction *)
Definition increment (x : nat) : itree ioE nat :=
  c <- atomically (new_tvar x) ;;
  atomically (modify_tvar c S) ;;
  atomically (read_tvar c).

(* 3) Test that a transaction can read its own writes *)
Definition write_read (x : nat) : itree ioE nat :=
  c <- atomically (new_tvar 0) ;;
  atomically (
    write_tvar c x ;;
    read_tvar c
  ).

(* 4) A small queue modeled as list nat inside a TVar *)

(* push at tail *)
Definition stm_enqueue (q : TVar (list nat)) (x : nat) : itree stmE unit :=
  xs <- read_tvar q ;;
  write_tvar q (xs ++ [x]).

(* pop from head; retry if empty *)
Definition stm_dequeue (q : TVar (list nat)) : itree stmE nat :=
  xs <- read_tvar q ;;
  match xs with
  | []      => retry
  | y :: ys => write_tvar q ys ;; Ret y
  end.

(* tryDequeue with default, using or_else to avoid blocking *)
Definition stm_tryDequeue (q : TVar (list nat)) (dflt : nat) : itree stmE nat :=
  or_else (stm_dequeue q) (Ret dflt).

(* smoke test: enqueue then dequeue must return the enqueued element *)
Definition io_queue_roundtrip (x y : nat) : itree ioE nat :=
  q <- atomically (new_tvar ([] : list nat)) ;;
  atomically (stm_enqueue q x ;; stm_enqueue q y) ;;
  atomically (stm_dequeue q).

(* 5) or_else + retry behavior *)
(* First branch retries on empty; second returns a constant 42 *)
Definition stm_orElse_retry_example (_ : unit) : itree stmE nat :=
  q <- new_tvar ([] : list nat) ;;
  or_else (stm_dequeue q) (Ret 42).

Definition io_orElse_retry_example : itree ioE nat :=
  atomically (stm_orElse_retry_example tt).

End stmtest.

Crane Extraction "stm" stmtest.
