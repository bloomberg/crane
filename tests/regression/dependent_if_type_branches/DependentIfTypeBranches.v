From Crane Require Import Extraction.
From Crane Require Import Mapping.Std.
Require Import Crane.Mapping.Std.NatInt.
(** A definition whose return type is a dependent [if] computing [nat] in one
    branch and [nat -> nat] in the other erases to [std::any]: the returned
    closure is stored through the canonical adapter and the application site
    casts it back. *)

Module DependentIfTypeBranches.
Definition choose (n : nat) : if Nat.eqb n 0 then nat else (nat -> nat) :=
  match Nat.eqb n 0 as b return (if b then nat else (nat -> nat)) with
  | true => 7
  | false => fun k => k + 1
  end.
Definition go : nat := (choose 1) 41 + (choose 0).
End DependentIfTypeBranches.
Crane Extraction "dependent_if_type_branches" DependentIfTypeBranches.
