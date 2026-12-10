(** Under [Mapping.NatGMP], [Nat.modulo a b] is the text
    [b ? a % b : a].  When [a] was itself arithmetic, spliced twice, the
    two branches were different GMP expression template types:
    [if (((97_mpz) ? (i * (5_mpz)) % (97_mpz) : (i * (5_mpz))) == (6_mpz))]
    gave "incompatible operand types"; the divisor of [Nat.div a (x + 1)]
    in the condition, [x + 1], "is not contextually convertible to
    'bool'".  An argument a mapping splices more than once is bound to a
    local of the value's type first, which was done in a [return] or an
    [if] but not in the scrutinee of a mapped match such as [bool]'s
    [if (%scrut) ...]; it now is wherever the template reads the scrutinee
    before any branch: [mpz_class mul1 = i * (5_mpz);].  The mapping-text
    sibling of [ternary_operand_gmp].
    Found by cranefuzz (round 46, FZ_GMP modes, seeds 46001/46003/46005/
    46006). *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatGMP.

Module NatModOperandTernaryGmp.
Definition f (i : nat) : nat := if Nat.eqb (Nat.modulo (i * 5) 97) 6 then 1 else 2.
Definition g (i : nat) : nat := if Nat.ltb (Nat.modulo (i + 5) 97) 7 then 1 else 2.
Definition r1 : nat := f 40.
Definition r2 : nat := g 96.
Definition h (a x : nat) : nat := if Nat.eqb (Nat.div a (x + 1)) 2 then 5 else 6.
Definition r3 : nat := h 7 2.
End NatModOperandTernaryGmp.

Crane Extraction "nat_mod_operand_ternary_gmp" NatModOperandTernaryGmp.
