(** Crane bug: a class declared in a nested [Module] whose field is an
    [EqDec] was written as a concept at the top of the header, ahead of the
    file-scope [template <typename A> using EqDec = ...;] its requirement
    [{ I::t_dec() } -> std::convertible_to<EqDec<typename I::t>>] names, so
    the header did not compile: [use of undeclared identifier 'EqDec'].  The
    same class at the file module's top level was written after the alias.
    The elements that move ahead of the concepts (a [using] has no forward
    declaration) were found from the field types of the classes at the top
    of each file only; those of a nested module's classes, whose concepts
    go to the top of the file as well, now count too, except what the
    nested module itself declares.
    Expected: [g = true]. *)
From Stdlib Require Import Classes.EquivDec.
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.

Module NestedModuleConceptBeforeAlias.

Module Inner.

Class C : Type := { t : Set; t_dec :: EqDec t eq; get : t }.

Definition bool_dec : forall x y : bool, {x = y} + {x <> y}.
Proof. decide equality. Defined.

#[export] Instance c : C := { t := bool; t_dec := bool_dec; get := true }.

Definition g : bool := if equiv_dec get get then true else false.

End Inner.

End NestedModuleConceptBeforeAlias.

Crane Extraction "nested_module_concept_before_alias" NestedModuleConceptBeforeAlias.
