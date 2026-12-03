(** A type-class field [T : Set] typing an inductive's constructor is
    emitted as the file-scope alias [using T = crane::obj;].  The out-of-line
    definition of [g] in the .cpp must name it bare, as the header does, not
    as the member [ClassFieldTypeQualified::T] the struct never declares.
    Found extracting qedb (Q*cert's [foreign_runtime] pattern). *)
From Crane Require Extraction.

Class C : Type := { T : Set; n : nat }.
Inductive e {c : C} : Set := E : T -> e.
#[export] Instance i : C := { T := nat; n := 0 }.

Module ClassFieldTypeQualified.

Definition g (x : e) : nat := 0.

End ClassFieldTypeQualified.

Crane Extraction "class_field_type_qualified" ClassFieldTypeQualified.
