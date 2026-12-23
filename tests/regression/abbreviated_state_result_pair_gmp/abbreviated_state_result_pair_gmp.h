#pragma once
/// @file
/// Under `Mapping.NatGMP`, a lambda of no stated result (the body of a
/// polymorphic function whose result type abbreviates a function type) answers
/// a pair holding a computed number. The number, a GMP expression template over
/// the temporary `mpz_class(s)`, is constructed as an `mpz_class` inside
/// `std::make_pair`, so the deduced pair holds a value rather than a reference
/// to a dead temporary. Expected: `t = 4`.

#include "fn.h"
#include <gmpxx.h>
#include <utility>

struct AbbreviatedStateResultPairGmp {
  template <typename A>
  using st = crane::fn<std::pair<A, mpz_class>(mpz_class)>;

  template <typename A> static st<A> lift(A m) {
    return [=, m = std::move(m)](const mpz_class &s) {
      return std::make_pair(m, mpz_class(mpz_class(s) + 1));
    };
  }

  static inline const mpz_class t = lift<mpz_class>((7_mpz))((3_mpz)).second;
};
