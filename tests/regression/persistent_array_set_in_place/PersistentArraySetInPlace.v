(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug: [PrimArray.set] read its array, so a named array -- a
    parameter, a let-bound value, a fold's accumulator -- always reached the
    overload of [persistent_array::set] that copies. A loop setting an array
    it does not keep copied the whole array at every step: filling a million
    entries copied eight megabytes a million times. [set] now takes its
    array, which is passed as an rvalue at its last use and updated in place
    when nothing else holds it; one still used afterwards is copied, so
    every earlier version still reads as it did. *)

From Stdlib Require Import List.
Import ListNotations.
From Crane Require Import Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Corelib Require Import PrimInt63 PrimArray.
From Crane Require Import Mapping.Std.

Module PersistentArraySetInPlace.

(** Set [count] entries from [i] on, each to the low digit of how many are
    left to set, itself included. *)
Fixpoint fill_row (count : nat) (i : int) (a : array nat) : array nat :=
  match count with
  | O => a
  | S k =>
      let a' := PrimArray.set a i (Nat.modulo count 10) in
      fill_row k (PrimInt63.add i 1) a'
  end.

(** [rows] rows of [width] entries: a million sets, nested so that neither
    recursion is deep. *)
Fixpoint fill (rows width : nat) (row : int) (a : array nat) : array nat :=
  match rows with
  | O => a
  | S r =>
      fill r width (PrimInt63.add row 1)
        (fill_row width (PrimInt63.mul row 1000) a)
  end.

Definition big : array nat := fill 1000 1000 0 (PrimArray.make 1000000 7).

(** The same through [fold_left], whose accumulator is a function's
    parameter. *)
Definition by_fold (l : list int) (a : array nat) : array nat :=
  fold_left (fun acc i => PrimArray.set acc i 1) l a.

(** An array still read after [set]: the set copies, and the old array keeps
    its value. *)
Definition kept : nat * nat :=
  let a := PrimArray.make 4 0 in
  let b := PrimArray.set a 2 5 in
  (PrimArray.get a 2, PrimArray.get b 2).

(** Two arrays set from one: each sees only its own change. *)
Definition branches : nat * nat * nat :=
  let a := PrimArray.make 4 0 in
  let b := PrimArray.set a 1 1 in
  let c := PrimArray.set a 1 2 in
  (PrimArray.get a 1, PrimArray.get b 1, PrimArray.get c 1).

End PersistentArraySetInPlace.

Crane Extraction "persistent_array_set_in_place" PersistentArraySetInPlace.
