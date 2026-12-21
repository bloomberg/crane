(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Church numerals stored in a [list church]: [c_zero : church] is
    declared at the alias, so it is a template over the unfolded
    quantifier, taking its callable as [F &&], and as an element it is an
    adapter at the box.  Fixed: with no slot type stated for the element,
    the adapter was lowered with no type (CRANE_CHECK_IR: typed lowering, a
    global lowered without a type).  It is at the use's instantiation of
    the global. *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module ChurchListAdapterType.
  Definition church : Type := forall X, (X -> X) -> X -> X.
  Definition c_zero : church := fun X f x => x.
  Definition c_succ (c : church) : church := fun X f x => f (c X f x).
  Definition c_nat (c : church) : nat := c nat S 0.
  Definition cn : forall X, (X -> X) -> X -> X := fun X f x => c_zero X f (f x).
  Definition t_1 : nat := fold_left (fun acc c => acc * 3 + c_nat c) [c_zero; cn; c_succ cn] 0.
End ChurchListAdapterType.

Crane Extraction "church_list_adapter_type" ChurchListAdapterType.
