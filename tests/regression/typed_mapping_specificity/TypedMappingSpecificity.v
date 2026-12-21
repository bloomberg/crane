(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Of several typed mappings that apply, the most specific is chosen.

    [cell_any] maps every [cell A B]; [cell_bool] only [cell bool B] and
    [cell_nat] only [cell A nat].  [cell_bool]'s pattern is an instance of
    [cell_any]'s (and not conversely), so it is chosen for [cell bool unit];
    for [cell bool nat] both [cell_bool] and [cell_nat] apply and neither
    is an instance of the other: an ambiguity naming the three.  The checks
    run while TypedMappingSpecificity.vo is built; the extraction at the
    end does not use the mappings (tests/regression/st_bool_arrays extracts
    two mappings of one head, ST arrays of [nat] and of [bool], in one
    unit). *)

From Corelib Require Import PrimString.
From Stdlib Require Import List.
Import ListNotations.
From Crane Require Import Extraction Mapping.Descriptor Mapping.Cpp.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.

Open Scope pstring_scope.

Axiom cell : Type -> Type -> Type.

Module Mappings.
  #[export] Instance cell_any (A B : Type) : TypeMapping (cell A B) :=
    value_type [] (Crane.Cpp.Name "cell_any") BitCopy.
  #[export] Instance cell_bool (B : Type) : TypeMapping (cell bool B) :=
    value_type [] (Crane.Cpp.Name "cell_bool") BitCopy.
  #[export] Instance cell_nat (A : Type) : TypeMapping (cell A nat) :=
    value_type [] (Crane.Cpp.Name "cell_nat") BitCopy.
End Mappings.

Module Specificity.
  Import Mappings.
  Crane Check Mapping (cell unit unit) Selects Mappings.cell_any.
  Crane Check Mapping (cell bool unit) Selects Mappings.cell_bool.
  Crane Check Mapping (cell unit nat) Selects Mappings.cell_nat.
  Crane Check Mapping (cell bool nat) Fails With
    "Ambiguous type mapping for (cell bool nat): the instances
     CraneTestsRegression.typed_mapping_specificity.TypedMappingSpecificity.Mappings.cell_any,
     CraneTestsRegression.typed_mapping_specificity.TypedMappingSpecificity.Mappings.cell_bool,
     CraneTestsRegression.typed_mapping_specificity.TypedMappingSpecificity.Mappings.cell_nat
     all apply.  None is more specific than all the others".
End Specificity.

Module Sample.
  Definition answer : nat := 42.
End Sample.

Crane Extraction "typed_mapping_specificity" Sample.
