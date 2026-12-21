(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A partial application of a declaration returning a box behind a type
    alias for an arrow, [pick true] at [fn_of (idx b)], eta-expanded into a
    function of the rest.  The call applying both arguments gets the box
    back; the declaration's box was found only where its C++ type's own
    result printed as one, not at the end of an alias's arrow in its result,
    so the call returned the box as the [uint64_t] it should hold. *)

From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.

Module BoxedPartialAliasArrow.

Definition fn_of (A : Type) : Type := nat -> A.
Definition idx (b : bool) : Type := if b then nat else bool.

Definition pick (b : bool) : fn_of (idx b) :=
  match b with true => fun k => k + 1 | false => fun k => Nat.eqb k 0 end.

Definition partial : nat -> nat := pick true.
Definition partial_flag : nat -> bool := pick false.

Definition r : nat := partial 4.
Definition f : bool := partial_flag 0.

End BoxedPartialAliasArrow.

Crane Extraction "boxed_partial_alias_arrow" BoxedPartialAliasArrow.
