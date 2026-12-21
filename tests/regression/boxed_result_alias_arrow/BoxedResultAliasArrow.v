(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A declaration returning a box behind a type alias for an arrow: its C++
    type flattens the alias's arrow into its domain, so it looks to take
    two arguments where its Core type, and its C++ declaration, take one.
    A call applying both gets the box back; one applying only the first
    gets the callable. *)

From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.

Module BoxedResultAliasArrow.

Definition fn_of (A : Type) : Type := nat -> A.
Definition idx (b : bool) : Type := if b then nat else bool.

Definition pick (b : bool) : fn_of (idx b) :=
  match b with true => fun k => k + 1 | false => fun k => Nat.eqb k 0 end.

Definition applied_both : nat := pick true 4.
Definition applied_flag : bool := pick false 0.

End BoxedResultAliasArrow.

Crane Extraction "boxed_result_alias_arrow" BoxedResultAliasArrow.
