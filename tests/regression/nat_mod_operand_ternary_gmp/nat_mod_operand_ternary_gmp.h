#pragma once
/// @file
/// Under `Mapping.NatGMP`, `Nat.modulo a b` is the text
/// <tt>b \? a \% b : a</tt>. When `a` was itself arithmetic, spliced twice, the
/// two branches were different GMP expression template types:
/// <tt>if (((97_mpz) \? (i * (5_mpz)) \% (97_mpz) : (i * (5_mpz))) == (6_mpz))</tt>
/// gave "incompatible operand types"; the divisor of `Nat.div a (x + 1)` in the
/// condition, `x + 1`, "is not contextually convertible to 'bool'". An argument
/// a mapping splices more than once is bound to a local of the value's type
/// first, which was done in a `return` or an `if` but not in the scrutinee of a
/// mapped match such as `bool`'s `if (%scrut) ...`; it now is wherever the
/// template reads the scrutinee before any branch:
/// `mpz_class mul1 = i * (5_mpz);`. The mapping-text sibling of
/// `ternary_operand_gmp`. Found by cranefuzz (round 46, FZ_GMP modes, seeds
/// 46001/46003/46005/ 46006).

#include <gmpxx.h>

struct NatModOperandTernaryGmp {
  static mpz_class f(const mpz_class &i);
  static mpz_class g(const mpz_class &i);
  static inline const mpz_class r1 = f((40_mpz));
  static inline const mpz_class r2 = g((96_mpz));
  static mpz_class h(const mpz_class &a, const mpz_class &x);
  static inline const mpz_class r3 = h((7_mpz), (2_mpz));
};
