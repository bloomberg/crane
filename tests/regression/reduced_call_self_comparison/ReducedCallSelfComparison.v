(** A call of a fixpoint on a constructor in the parameter it matches,
    [fold_left g [] a], is reduced to [a]; the comparison around it,
    [Nat.ltb a a], was left as [a < a] ([-Wtautological-compare]).  A
    comparison of one value with itself a reduction leaves is folded.
    Ephyra round 42.
    Expected: [t] is 2. *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.

Module ReducedCallSelfComparison.

Definition f (a : nat) : nat :=
  if Nat.ltb a (fold_left (fun (acc : nat) (_ : bool) => 0) (@nil bool) a) then 1 else 2.

Definition t : nat := f 3.

End ReducedCallSelfComparison.

Crane Extraction "reduced_call_self_comparison" ReducedCallSelfComparison.
