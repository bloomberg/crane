(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Church exponentiation, [c_exp a b := fun X => b (X -> X) (a X)]: a
    quantified value instantiated at a function type and given a partial
    instantiation (see rank2_instantiated_at_function).  Found by Ephyra
    (FZ_RANK2).  Expected: compiles; [t_1 = 8]. *)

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
