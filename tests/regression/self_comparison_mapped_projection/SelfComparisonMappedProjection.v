(** Ephyra round 41: a self-comparison of one
    pair component, [Nat.eqb (fst p) (fst p)].  [fst] is an operation
    mapping, so the self-comparison fold did not count [fst p] twice as one
    value, and the comparison was written [p.first == p.first] (clang:
    self-comparison always evaluates to true, -Wtautological-compare).
    Fixed: Core_util.same_value counts a pure operation mapping applied to
    one value twice as one value.
    Expected: [t = 16], [u (3, 4) = 1]. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.

Module SelfComparisonMappedProjection.

Definition t : nat :=
  let p := (18 + 255, 4) in if Nat.eqb (fst p) (fst p) then 16 else snd p.

Definition u (p : nat * nat) : nat := if Nat.leb (snd p) (snd p) then 1 else 0.

End SelfComparisonMappedProjection.

Crane Extraction "self_comparison_mapped_projection" SelfComparisonMappedProjection.
