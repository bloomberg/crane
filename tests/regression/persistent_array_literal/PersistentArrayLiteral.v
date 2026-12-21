(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug: an array literal, elements [a], [b], [c] and default [d], was
    printed as the braced list [{a, b, c}]. [persistent_array] has no constructor that takes
    one, so the generated C++ did not compile, and the default [d] was
    dropped. A literal is what [Eval vm_compute] leaves of a table computed
    in Rocq, so a table precomputed that way could not be extracted. It is
    now its type's constructor, [persistent_array<T>({a, b, c}, d)]. *)

From Crane Require Import Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Corelib Require Import PrimInt63 PrimArray.
From Crane Require Import Mapping.Std.

Module PersistentArrayLiteral.

(** A literal held by a constant. *)
Definition digits : array nat := [| 3; 1; 4; 1; 5 | 9 |].

(** Read inside the literal and past its end, where the default answers. *)
Definition third : nat := PrimArray.get digits 2.
Definition past_end : nat := PrimArray.get digits 7.
Definition size : int := PrimArray.length digits.

(** A literal used directly as the receiver of an operation. *)
Definition inline_get (i : int) : nat := PrimArray.get [| 2; 7; 1; 8 | 0 |] i.

(** A literal returned from a function, and one set afterwards. *)
Definition pick (b : bool) : array nat :=
  if b then [| 1; 2 | 0 |] else [| 5; 6; 7 | 4 |].
Definition picked_default : nat := PrimArray.default (pick false).
Definition updated : nat := PrimArray.get (PrimArray.set (pick true) 1 42) 1.

(** A literal of literals. *)
Definition grid : array (array nat) :=
  [| [| 1; 2 | 0 |]; [| 3; 4 | 0 |] | [| | 0 |] |].
Definition corner : nat := PrimArray.get (PrimArray.get grid 1) 1.

(** The computed table a literal usually comes from. *)
Definition squares : array nat :=
  Eval vm_compute in
    PrimArray.set (PrimArray.set (PrimArray.set (PrimArray.make 3 0) 0 0) 1 1) 2 4.

End PersistentArrayLiteral.

Crane Extraction "persistent_array_literal" PersistentArrayLiteral.
