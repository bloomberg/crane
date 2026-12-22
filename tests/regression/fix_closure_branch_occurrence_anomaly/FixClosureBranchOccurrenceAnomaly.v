(** A fixpoint returning closures picks one by an [if] whose condition is a
    match on [t] again, with a nested match in the arm of [A].  Applying
    the closures to the parameter eta-expansion adds copies a branch into
    several, and each copy is given occurrences of its own.
    Expected: extracts under [CRANE_CHECK_IR]; [t = 2]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module FixClosureBranchOccurrenceAnomaly.
Inductive e : Type := A : nat -> e | B : e -> e | C : e.

Fixpoint f (t : e) (z : nat) : nat -> list nat :=
  match t with
  | A n =>
    if match t with
       | A m => match m with O => false | S _ => false end
       | C => Nat.even z
       | _ => false
       end
    then (fun y => [1]) else (fun y => [n])
  | C => fun x => []
  | B u => f u z
  end.

Definition t : nat := match f (B (A 2)) 1 3 with x :: _ => x | [] => 0 end.
End FixClosureBranchOccurrenceAnomaly.

Crane Extraction "fix_closure_branch_occurrence_anomaly" FixClosureBranchOccurrenceAnomaly.
