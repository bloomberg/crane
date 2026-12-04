(** Crane bug: a class declared in a nested [Module] whose field is an
    [EqDec] is written as a concept at the top of the header, ahead of the
    file-scope [template <typename A> using EqDec = ...;] its requirement
    [{ I::t_dec() } -> std::convertible_to<EqDec<typename I::t>>] names, so
    the header does not compile: [use of undeclared identifier 'EqDec'].  The
    same class at the file module's top level is written after the alias.
    Expected: [g = true]. *)
From Stdlib Require Import Classes.EquivDec.
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.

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
