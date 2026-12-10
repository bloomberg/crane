#pragma once
/// @file
/// Crane bug: under `Mapping.NGMP`, `N.modulo a b` is the text
/// <tt>(b == 0 \? a : a \% b)</tt>. In a constant's initialiser, an arithmetic
/// `a` (`4 + 1`, or `N.succ 4`) is spliced twice, and the two branches are
/// different GMP expression-template types:
/// <tt>((7_mpz) == 0 \? ((4_mpz) + 1) : ((4_mpz) + 1) \% (7_mpz))</tt> gives
/// "incompatible operand types". In a function body the operand is bound to an
/// `mpz_class` local first (`mpz_class add1 = a + (1_mpz);`), as
/// `nat_mod_operand_ternary_gmp`'s fix does, and it compiles; a constant's
/// initialiser is an expression with nowhere to put that local. `N.div`'s text
/// casts its branches and compiles. Found by cranefuzz (round 49, FZ_GMP
/// FZ_LITERALS mode, seed 49003). Expected: compiles; `t = 5`.

#include <gmpxx.h>

struct ConstantMappedOperandSplicedGmp {
  static inline const mpz_class t = []() -> mpz_class {
    mpz_class add1 = (4_mpz) + (1_mpz);
    return (7_mpz) == 0 ? add1 : add1 % (7_mpz);
  }();
};
