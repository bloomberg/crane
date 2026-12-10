#pragma once
/// @file
/// Under `Mapping.NatGMP`, a `match` on `nat` arithmetic bound its scrutinee as
/// `auto _cs = a * (3_mpz);`. `auto` kept GMP's expression template, which
/// refers to the temporary `3_mpz`, dead at the end of the declaration;
/// `_cs <= 0` and `_cs - 1` then read freed memory: `f 4` came out 50 instead
/// of 10 and `s` took the wrong branch. The cached scrutinee is now declared at
/// the value's type when it is a mapping's text computing a plain value:
/// `mpz_class _cs = a * (3_mpz);`. The scrutinee sibling of
/// `auto_expression_template_gmp`. Found by cranefuzz (round 47, FZ_GMP SAN
/// mode, seed 47003).

#include <gmpxx.h>

struct MatchScrutineeAutoExpressionTemplateGmp {
  static mpz_class f(const mpz_class &a);
  static inline const mpz_class r = f((4_mpz));
  static inline const mpz_class s = []() -> mpz_class {
    mpz_class _cs = (8_mpz) + (0_mpz);
    if (_cs <= 0) {
      return (1_mpz);
    } else {
      mpz_class m = _cs - 1;
      if (m <= 0) {
        return (1_mpz);
      } else {
        return (2_mpz);
      }
    }
  }();
};
