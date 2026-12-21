(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A monad morphism over an abbreviation of a function type, [rd X :=
    nat -> X]: the generic lambda passed for [h] takes its type tag and a
    [rd<X>], which is a [crane::fn<X(uint64_t)>].  Fixed: only a parameter
    written as a function type was kept out of deduction, so [rd<X>] took
    part in it, and the lambda argument [h] is called with deduced nothing
    ("no matching function for call to object").  Every parameter but the
    deducing one now spells [X] in a non-deduced context. *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module Rank2TaggedAbbreviationParam.
  Definition rd (A : Type) : Type := nat -> A.
  Definition mm : forall X, rd X -> rd X := fun X r s => r (s + 2).
  Definition hoist (h : forall X, rd X -> rd X) : nat := h nat (fun s => s + 3) 1 + (if h bool (fun s => Nat.even s) 0 then 1 else 0).
  Definition t_1 : nat := hoist mm.
End Rank2TaggedAbbreviationParam.

Crane Extraction "rank2_tagged_abbreviation_param" Rank2TaggedAbbreviationParam.
