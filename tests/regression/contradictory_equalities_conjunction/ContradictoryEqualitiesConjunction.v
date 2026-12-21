(** A conjunction of two tests of one value for equality with different
    literals, [andb (N.eqb c 2147483648) (N.eqb 20 c)], written
    [c == 2147483648u && 20u == c] (-Wtautological-overlap-compare).
    Pre-existing on main.  Ephyra round 43 (FZ_LITERALS).

    Fixed: [Core_util.fold_self_comparison] folds such a conjunction to
    [false], and the fold of spines reduces the conditional it leaves.
    Expected: [t] is 3. *)

From Crane Require Import Mapping.Std.NatInt Mapping.Std.NInt.
From Crane Require Extraction.
From Stdlib Require Import NArith.

Module ContradictoryEqualitiesConjunction.

Definition f (c : N) (x : nat) : nat :=
  if andb (N.eqb c 2147483648%N) (N.eqb 20%N c) then 1
  else if andb (Nat.eqb x 3) (Nat.eqb x 4) then 2
  else 3.

Definition t : nat := f 20 3.

End ContradictoryEqualitiesConjunction.

Crane Extraction "contradictory_equalities_conjunction" ContradictoryEqualitiesConjunction.
