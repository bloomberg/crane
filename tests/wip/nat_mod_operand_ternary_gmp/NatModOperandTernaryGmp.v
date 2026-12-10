(** Crane bug: under [Mapping.NatGMP], [Nat.modulo a b] is written
    [b ? a % b : a].  When [a] is itself arithmetic, the two branches are
    different GMP expression template types, and a comparison of the
    result does not compile:
    [if (((97_mpz) ? (i * (5_mpz)) % (97_mpz) : (i * (5_mpz))) == (6_mpz))]
    gives "incompatible operand types".  [Nat.modulo i 97] (a variable)
    and [Nat.div] compile, and so does the same [Nat.eqb] returned rather
    than branched on.  The mapping-text sibling of [ternary_operand_gmp]
    (fixed in 70a2a14b2 for [if]): the conditional comes from the
    mapping, not from a Rocq [if].
    Found by cranefuzz (round 46, FZ_GMP modes, seeds 46001/46005/46006;
    the most common round-46 failure).
    The divisor has the same problem in the condition: [Nat.div a (x + 1)]
    compared is [((x + 1) ? a / (x + 1) : 0) ...], and the expression
    template [x + 1] "is not contextually convertible to 'bool'" ([h],
    round 46 seed 46003).
    Expected: compiles; [r1 = 1], [r2 = 1], [r3 = 5]. *)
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
