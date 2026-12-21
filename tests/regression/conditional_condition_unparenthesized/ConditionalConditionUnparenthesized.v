(** Regression: a conditional whose condition is itself a conditional,
    returned as an expression, was printed without parentheses around the
    condition, [return b ? c : false ? A : B], which C++ groups as
    [b ? c : (false ? A : B)]: [f true true] returned [Some 1] (the [bool]
    [c] converted) instead of [Some 3].  The condition reached the printer
    as a mapping's text [%scrut] (bool's case test), whose hole was taken
    as delimited because nothing surrounds it.  A hole at the edge of a
    mapping's text is now delimited only where the text itself is (an
    argument, an initialiser, a returned value, a statement), so the inner
    conditional is parenthesised.
    Found by cranefuzz (round 45, default mode, seed 45001).
    Expected: [f true true = Some 3], [f true false = Some 4],
    [f false true = Some 4], [g true = Some (Some 0)]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.

Module ConditionalConditionUnparenthesized.
Definition f (b c : bool) : option nat :=
  if (if b then c else false) then Some 3 else Some 4.

Definition g (b : bool) : option (option nat) :=
  if (match b with true => true | false => b end) then Some (Some 0) else Some None.
End ConditionalConditionUnparenthesized.

Crane Extraction "conditional_condition_unparenthesized" ConditionalConditionUnparenthesized.
