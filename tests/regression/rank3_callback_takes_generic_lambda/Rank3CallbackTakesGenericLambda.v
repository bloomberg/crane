(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Functions whose parameter is a function of a polymorphic function: the
    callback is given a generic lambda, not a function at the box, and a
    definition passed as the callback goes under one taking [auto &&].
    Expected: compiles; [t1 = 13], [t2 = 17], [t3 = 95], [t4 = 565], [t5 = 16], [t6 = 6]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module Rank3CallbackTakesGenericLambda.

Definition ht : Type := forall X : Type, option X -> list X.
Definition nt : ht := fun _ a => match a with Some x => [x] | None => [] end.
Definition use (h : ht) : nat := length (h nat (Some 3)) + hd 0 (h nat (Some 4)).

(** Given a definition, and a function written in place. *)
Definition both (k : ht -> nat) : nat :=
  k nt + k (fun X a => match a with Some x => [x; x; x] | None => [] end) + 1.
Definition t1 : nat := both use.
Definition t2 : nat := both (fun h => length (h bool (Some true)) + length (h nat (Some 1)) + 4).

(** Beside another argument, on either side. *)
Definition before (k : ht -> nat -> nat) : nat := k nt 3.
Definition after (k : nat -> ht -> nat) : nat := k 3 nt.
Definition t3 : nat := before (fun h n => use h + n) * 10 + after (fun n h => use h * n).

(** Passed on, wrapped in a function that captures it, and let-bound. *)
Definition only (k : ht -> nat) : nat := k nt.
Definition forward (k : ht -> nat) : nat := only k.
Definition wrap (k : ht -> nat) : nat := only (fun h => k h + 1).
Definition bound (k : ht -> nat) : nat := let j := k in j nt.
Definition t4 : nat := forward use * 100 + wrap use * 10 + bound use.

(** Called by a fixpoint, and answering any type. *)
Fixpoint times (k : ht -> nat) (n : nat) : nat :=
  match n with 0 => 0 | S m => k nt + times k m end.
Definition answer {R : Type} (k : ht -> R) : R := k nt.
Definition t5 : nat := times use 3 + length (answer (fun h => h nat (Some 2))).

(** One quantifier deeper: the callback takes a function like [only]. *)
Definition rank4 (j : (ht -> nat) -> nat) : nat := j use + 1.
Definition t6 : nat := rank4 only.

End Rank3CallbackTakesGenericLambda.

Crane Extraction "rank3_callback_takes_generic_lambda" Rank3CallbackTakesGenericLambda.
