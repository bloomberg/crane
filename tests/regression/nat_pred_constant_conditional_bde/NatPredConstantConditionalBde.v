(** Ephyra round 40: under [Mapping.BDE.NatInt], [Nat.pred], [Nat.div] and
    [Nat.modulo] tested their [unsigned int] argument as a condition,
    [n ? n - 1 : n].  A constant whose argument is a
    conditional of literals cannot bind the argument to a local, so it is
    written in place, and clang rejected [(!(false) ? 9u : 75u) ? ...] with
    -Wtautological-constant-compare (converting the result of '?:' with
    integer constants to a boolean always evaluates to 'true').  Fixed: the
    mappings compare with zero, [n != 0 ? n - 1 : n].  Expected: [t = 8],
    [q = 50]. *)
From Crane Require Import Mapping.BDE.NatInt Mapping.BDE.
From Crane Require Extraction.

Module NatPredConstantConditionalBde.

Definition t : nat := Nat.pred (if negb false then 9 else 75).
Definition q : nat := Nat.div 100 (if negb false then 2 else 3).

End NatPredConstantConditionalBde.

Crane Extraction "nat_pred_constant_conditional_bde" NatPredConstantConditionalBde.
