(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Church exponentiation, [c_exp a b := fun X => b (X -> X) (a X)]: a
    quantified value instantiated at a function type, [b (X -> X)], and
    applied to a partial instantiation [a X].  Expected: 8.  Actual: "call
    to deleted function call operator in type __bind_front_t<...>".  Fails
    on main 365a475ea too (differently).  Found by Ephyra round 32
    (FZ_RANK2). *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module ChurchExpDeletedCall.
  Definition church : Type := forall X, (X -> X) -> X -> X.
  Definition c_of (n : nat) : church := fun X f x => Nat.iter n f x.
  Definition c_exp (a b : church) : church := fun X => b (X -> X) (a X).
  Definition cn : forall X, (X -> X) -> X -> X := c_exp (c_of 2) (c_of 3).
  Definition t_1 : nat := cn nat S 0.
End ChurchExpDeletedCall.

Crane Extraction "church_exp_deleted_call" ChurchExpDeletedCall.
