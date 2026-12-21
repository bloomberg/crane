(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A match on a variable an enclosing match already took apart takes the
    branch known to apply: [head_or], inlined into the [cons] branch of a
    match on [l], matches [l] again, and its [nil] branch is dead.  The
    generated [first_plus_length] tests [l] once and reads the head the
    outer match bound twice. *)

From Stdlib Require Import List.
Import ListNotations.
From Crane Require Import Extraction.
From Crane Require Import Mapping.Std.NatInt.

Module KnownConstructorMatch.

Definition head_or {A : Type} (d : A) (l : list A) : A :=
  match l with
  | [] => d
  | x :: _ => x
  end.

Crane Extraction Inline head_or.

Definition first_plus_length (l : list nat) : nat :=
  match l with
  | [] => 0
  | x :: xs => x + head_or 7 l + length xs
  end.

End KnownConstructorMatch.

Crane Extraction "known_constructor_match" KnownConstructorMatch.
