(** A remainder by zero is folded to its dividend, [N.modulo n 0] to [n],
    which can leave a comparison of one value with itself,
    [N.leb n (N.modulo n 0)]: written [n <= n] ([-Wtautological-compare]).
    Ephyra round 42 (FZ_LITERALS, under BDE).

    Fixed: the fold of a spine folds a comparison of one value with itself
    too ([Numeral_literal.fold]).  Expected: [t] is 4. *)

From Crane Require Import Mapping.Std.NatInt Mapping.Std.NInt.
From Crane Require Extraction.
From Stdlib Require Import NArith.

Module SelfComparisonFoldedDivision.

Definition c : N := 2%N.
Definition f (n : N) : N := if N.leb n (N.modulo n 0) then n else 0%N.
Definition g (n : nat) : nat := if Nat.ltb n (Nat.modulo n 0) then 1 else 2.
Definition t : nat := N.to_nat (f c) + g 4.

End SelfComparisonFoldedDivision.

Crane Extraction "self_comparison_folded_division" SelfComparisonFoldedDivision.
