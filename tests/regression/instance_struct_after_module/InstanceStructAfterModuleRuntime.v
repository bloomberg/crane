(** The file module of [instance_struct_after_module]: an instance whose
    field is a function of this module, and a function of this module whose
    type mentions the instance's type field. *)
From Crane Require Import Mapping.Std.NatInt.

Class C : Type := { T : Set; size : T -> nat }.
Inductive e {c : C} : Set := E : T -> e.

Definition size_bool (b : bool) : nat := if b then 1 else 0.
#[export] Instance i : C := { T := bool; size := size_bool }.
Definition f (x : e) : nat := match x with E t => size t end.
