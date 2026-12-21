(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A direct call in a function body gives the conditional expression the
    callee's [nat] destination, while the enclosing function returns [bool]. *)
From Crane Require Import Extraction Mapping.Std.NatInt.

Module DirectCallArgumentPlan.

Definition is_small (n : nat) : bool := Nat.leb n 4.
Crane Extraction NoInline is_small.

Definition select (b : bool) (n : nat) : bool :=
  is_small (if b then n else S n).

End DirectCallArgumentPlan.

Crane Extraction "direct_call_argument_plan" DirectCallArgumentPlan.
