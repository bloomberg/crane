(** A value family named by a constant that ignores its index, [V _ := nat],
    passed to a function that takes a value at [V k] and a list of
    [{k & V k}].  The call reads the family at its applications, as the
    list's type does: both say the alias [V], so the value is not boxed and
    [put]'s [V] deduces one type.  Expected: compiles; [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module ConstantFamilyListDeduction.
Definition V (_ : nat) : Type := nat.

Definition put {K : Type} (V : K -> Type) (k : K) (v : V k)
    (m : list {k : K & V k}) : list {k : K & V k} := existT _ k v :: m.

Definition t : nat := List.length (put V 1 5 []).
End ConstantFamilyListDeduction.

Crane Extraction "constant_family_list_deduction" ConstantFamilyListDeduction.
