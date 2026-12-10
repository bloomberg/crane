(** Crane bug: under [Mapping.NGMP], [N.modulo a b] is the text
    [(b == 0 ? a : a % b)].  In a constant's initialiser, an arithmetic
    [a] ([4 + 1], or [N.succ 4]) is spliced twice, and the two branches are
    different GMP expression-template types:
    [((7_mpz) == 0 ? ((4_mpz) + 1) : ((4_mpz) + 1) % (7_mpz))] gives
    "incompatible operand types".  In a function body the operand is bound
    to an [mpz_class] local first ([mpz_class add1 = a + (1_mpz);]), as
    [nat_mod_operand_ternary_gmp]'s fix does, and it compiles; a constant's
    initialiser is an expression with nowhere to put that local.
    [N.div]'s text casts its branches and compiles.
    Found by cranefuzz (round 49, FZ_GMP FZ_LITERALS mode, seed 49003).
    Expected: compiles; [t = 5]. *)
From Crane Require Import Mapping.NatGMP Mapping.ZGMP Mapping.NGMP.
From Crane Require Extraction.
From Stdlib Require Import NArith.

Module ConstantMappedOperandSplicedGmp.
Definition t : N := N.modulo (4 + 1) 7.
End ConstantMappedOperandSplicedGmp.

Crane Extraction "constant_mapped_operand_spliced_gmp" ConstantMappedOperandSplicedGmp.
