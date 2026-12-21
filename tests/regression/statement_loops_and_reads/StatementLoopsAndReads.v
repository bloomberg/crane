(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Local loops run as statements, and records read from references:
    - [count_then_read]: a local fixpoint applied once for what it does,
      followed by more statements: its loop is written in place, leaving by
      [break], and tests where it starts;
    - [nested_counts]: one such loop inside another's step;
    - [total]: a record read from a reference and only read after: bound
      by [const] reference, not copied;
    - [total_then_reset]: a record read from a reference that is written
      before the record's fields are read: copied, so the fields are the
      old ones. *)

From Stdlib Require Import Arith.PeanoNat List.
From ITree Require Import Events.Exception ITree.
From Crane Require Monad.ST.
From Crane Require Import Mapping.Std.NatInt Monad.Error Monad.ITree.
Import Monads.
Import ListNotations.
Local Open Scope monad_scope.

(** A count and the elements counted. *)
Record tally := mk_tally { hits : nat; seen : list nat }.

Section Nats.
  (** The programs are polymorphic in [R], as [ST.run] requires. *)
  Context {R : ST.Refs}.
  (** Effects of a program whose store holds [nat]s. *)
  Notation E0 := (ST.stE R (fun _ : nat => nat) +' exceptE Err).

  (** Adds [n] to a reference one at a time, then doubles it. *)
  Definition count_then_read (n : nat) : itree E0 nat :=
    r <- ST.new_ref 0;;
    let fix go (k : nat) : itree E0 unit :=
      match k with
      | O => Ret tt
      | Datatypes.S k' => x <- ST.read_ref r;; ST.write_ref r (Datatypes.S x);; go k'
      end in
    go n;;
    x <- ST.read_ref r;;
    Ret (x + x).

  (** Adds [m] to a reference [n] times. *)
  Definition nested_counts (n m : nat) : itree E0 nat :=
    r <- ST.new_ref 0;;
    let fix outer (i : nat) : itree E0 unit :=
      match i with
      | O => Ret tt
      | Datatypes.S i' =>
          let fix inner (j : nat) : itree E0 unit :=
            match j with
            | O => Ret tt
            | Datatypes.S j' => x <- ST.read_ref r;; ST.write_ref r (Datatypes.S x);; inner j'
            end in
          inner m;;
          outer i'
      end in
    outer n;;
    ST.read_ref r.
End Nats.

Section Records.
  Context {R : ST.Refs}.
  (** Effects of a program whose store holds [tally]s. *)
  Notation E1 := (ST.stE R (fun _ : nat => tally) +' exceptE Err).

  (** The count and the number of elements of the tally [r] holds. *)
  Definition total (r : @ST.ref R tally) : itree E1 nat :=
    c <- ST.read_ref r;;
    Ret (hits c + length (seen c)).

  (** The same of the tally [r] held before it is replaced, plus the
      replacement's count. *)
  Definition total_then_reset (r : @ST.ref R tally) : itree E1 nat :=
    c <- ST.read_ref r;;
    ST.write_ref r (mk_tally 10 []);;
    c' <- ST.read_ref r;;
    Ret (hits c + length (seen c) + hits c').

  (** [total] and [total_then_reset] of a tally of [3] and [[1; 2]]. *)
  Definition read_fields : itree E1 (nat * nat) :=
    r <- ST.new_ref (mk_tally 3 [1; 2]);;
    a <- total r;;
    b <- total_then_reset r;;
    Ret (a, b).
End Records.

Module StatementLoopsAndReads.
  Definition count_then_read (n : nat) : nat := ST.run_cpp (@count_then_read ST.cpp_refs n).
  Definition nested_counts (n m : nat) : nat := ST.run_cpp (@nested_counts ST.cpp_refs n m).
  Definition read_fields : nat * nat := ST.run_cpp (@read_fields ST.cpp_refs).
End StatementLoopsAndReads.

Crane Extraction "statement_loops_and_reads" StatementLoopsAndReads.
