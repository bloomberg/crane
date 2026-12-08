#pragma once
/// @file
/// Crane bug, found adding statistical aggregates to qedb: under
/// `Mapping.ZGMP`,
/// `if c then (Z.sub a e, Z.add b e) else (Z.sub a e, Z.sub b e)` extracted to
/// a C++ conditional between two `std::make_pair` calls whose members are
/// different GMP expression template types, which clang rejects:
/// `incompatible operand types`. `Z.sub a e` against `Z.add b e` alone failed
/// the same way. A return whose value may be such a proxy is no longer folded
/// into a conditional.

#include <gmpxx.h>
#include <utility>

struct PairTernaryGmp {
  static std::pair<mpz_class, mpz_class>
  f(bool c, const mpz_class &a, const mpz_class &b, const mpz_class &e);
  static inline const mpz_class m = f(true, (1_mpz), (2_mpz), (3_mpz)).second;
};
