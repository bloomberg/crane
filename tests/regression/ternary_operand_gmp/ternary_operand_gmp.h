#pragma once
/// @file
/// Crane bug, found reverting qedb's workaround for pair_ternary_gmp: under
/// `Mapping.ZGMP`, an `if` whose branches are different GMP arithmetic, used as
/// an argument rather than returned, extracted to a C++ conditional between two
/// expression template types, which clang rejects:
/// `incompatible operand types`, in
/// <tt>std::make_pair(a, c \? (a + b) : (a - b))</tt> and
/// <tt>a * (c \? (a + b) : (a - b))</tt>. A choice whose branches may be such
/// proxies now converts each to the value's type,
/// <tt>c \? mpz_class(a + b) : mpz_class(a - b)</tt>.

#include <gmpxx.h>
#include <utility>

struct TernaryOperandGmp {
  static std::pair<mpz_class, mpz_class> f(bool c, const mpz_class &a,
                                           const mpz_class &b);
  static mpz_class g(bool c, const mpz_class &a, const mpz_class &b);
  static inline const mpz_class m = f(false, (1_mpz), (2_mpz)).second;
  static inline const mpz_class n = g(true, (2_mpz), (3_mpz));
};
