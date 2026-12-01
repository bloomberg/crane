(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Justine Frank's STM tests over the keyed TVars of her universe pattern
    (her [tests/monadic/stm/STMtest.v] on [justine/stm]): one transaction
    per step, the value types given by a small type universe [D].  TVars
    are [Monads.STM]'s, at [nat] locations and indices: index [0] holds
    [D Nat], every other [D (List Nat)].  Expected: 4, 5, 5, 6, 7.
    Actual: the typed-fit check rejects [basic_read], a [D] value put in an
    [itree] slot: [D Nat] is not reduced to [nat], since [D] is a fixpoint
    (Crane reduces a value-indexed family defined by a [match] only) and is
    skipped (a skipped family is not reduced either). *)

From Corelib Require Import PrimInt63.
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.NatInt Monads.ITree.
From Crane Require Monads.STM.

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

(** The value types of the TVars: [D Nat] at index [0], [D (List Nat)]
    elsewhere. *)
Notation V := (fun i : nat => match i return Type with 0 => D Nat | S _ => D (List Nat) end).

(** The events of a transaction. *)
Notation stmE := (STM.stmE nat V).
(** The events of a program: running transactions. *)
Notation stmIO := (STM.runStmE nat V).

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
Definition stm_tryDequeue (q : STM.tvar (V 1)) : itree stmE (option nat) :=
  STM.or_else (v <- stm_dequeue q ;; Ret (Some v)) (Ret None).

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

End STMUniverse.

Crane Extraction "stm_universe" STMUniverse.
