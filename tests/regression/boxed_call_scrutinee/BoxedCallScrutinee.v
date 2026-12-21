(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A call of a function declared to return a box -- its result type is a
    value-indexed family, [sel b], an alias of the box -- projected, matched
    on and passed on at the type its index reduces to.  A record read off
    it was read unopened ([make(false, n).py] on a [crane::obj]): the box
    was recognised only in a call through the erased convention or of a
    method, and a declaration's result only where it printed as the box,
    not under an alias's name. *)

From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module BoxedCallScrutinee.

Record pt : Type := mkpt { px : nat; py : nat }.

Definition sel (b : bool) : Type := if b then list nat else pt.

Definition make (b : bool) (n : nat) : sel b :=
  match b with true => [n; n + 1] | false => mkpt n (n * 2) end.

Definition py_of (n : nat) : nat := py (make false n).
Definition len_of (n : nat) : nat := length (make true n).
Definition matched_pt (n : nat) : nat := match make false n with mkpt a b => a + b end.

Definition p : nat := py_of 5.
Definition l : nat := len_of 1.
Definition m : nat := matched_pt 3.

End BoxedCallScrutinee.

Crane Extraction "boxed_call_scrutinee" BoxedCallScrutinee.
