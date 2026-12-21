(** A constructor field typed by the class field [T] takes the type the
    instance [i] gives it, [op], where [g : @e i -> nat] names [i] only in
    its type: [e]'s payload is spelled [i::T], so [i] is a dependency of [g]
    though no Core term names it.  It used to be left out, and the field
    fell back to the file-scope alias [crane::obj], which [f : op -> nat]
    cannot take.  Found extracting qedb (Q*cert's [foreign_runtime]
    pattern), the layer after [class_field_type_qualified]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.

Class C : Type := { T : Set; n : nat }.
Inductive e {c : C} : Set := E : T -> e.
Inductive op : Set := A | B.
#[export] Instance i : C := { T := op; n := 0 }.

Module ClassFieldValueAtInstanceType.

Definition f (x : op) : nat := match x with A => 0 | B => 1 end.
Definition g (x : e) : nat := match x with E t => f t end.
Definition m : nat := g (E B).

End ClassFieldValueAtInstanceType.

Crane Extraction "class_field_value_at_instance_type" ClassFieldValueAtInstanceType.
