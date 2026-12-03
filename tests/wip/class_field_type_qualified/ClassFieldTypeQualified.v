(** Crane bug, found extracting qedb (Q*cert's [foreign_runtime] pattern):
    a type-class field [T : Set] typing an inductive's constructor is emitted
    as the global alias [using T = crane::obj;], but the out-of-line
    definition of [g] in the .cpp spells it [ClassFieldTypeQualified::T],
    which names nothing: [error: no member named 'T'].  Does not reproduce
    with a one-field class (its projection reduces away), nor with the class
    declared inside the extracted module.  Expected: compiles.
    Present at dd3e87779. *)
From Crane Require Extraction.

Class C : Type := { T : Set; n : nat }.
Inductive e {c : C} : Set := E : T -> e.
#[export] Instance i : C := { T := nat; n := 0 }.

Module ClassFieldTypeQualified.

Definition g (x : e) : nat := 0.

End ClassFieldTypeQualified.

Crane Extraction "class_field_type_qualified" ClassFieldTypeQualified.
