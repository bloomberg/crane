(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A section's value parameter declared before a class instance: the
    definition takes the value first and the dictionary after it.  A regular
    argument's declared parameter was found by counting past the
    dictionaries as if they led, so the value argument was typed at the
    instance's parameter and the next at its neighbour's. *)

From Stdlib Require Import List.
Import ListNotations.

Module ValueSectionParamBeforeInstance.

Class Size (A : Type) := size : A -> nat.

#[global] Instance SizeNat : Size nat := fun n => n.
#[global] Instance SizeList {B : Type} : Size (list B) := @length B.

Section Measure.
  Variable step : nat -> nat.
  Context {A : Type} `{Size A}.
  Variable combine : A -> A -> A.

  Definition measure (a : A) : nat := step (size a).
  Definition measure2 (a b : A) : nat := step (size (combine a b)).
End Measure.

Definition m_nat : nat := measure (fun n => S n) 4.
Definition m_list : nat := measure (fun n => n + n) [1; 2; 3].
Definition m2_nat : nat := measure2 (fun n => n * 3) (fun x y => x + y) 2 5.
Definition m2_list : nat := measure2 S (@app nat) [1] [2; 3].

End ValueSectionParamBeforeInstance.

Require Crane.Extraction.
From Crane Require Import Mapping.Std.NatInt.
Crane Extraction "value_section_param_before_instance" ValueSectionParamBeforeInstance.
