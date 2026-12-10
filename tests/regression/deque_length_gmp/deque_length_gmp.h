#pragma once
/// @file
/// `Mapping.DequeList` wrote `length l` as `static_cast<uint64_t>(l.size())`
/// whatever `nat` is mapped to. Under `Mapping.NatGMP` the result was a
/// `uint64_t` where an `mpz_class` is expected: `n + length l` was "use of
/// overloaded operator '+' is ambiguous", and a constant `length [1; 2; 3]` an
/// ambiguous conversion (on macOS, where `uint64_t` is `unsigned long long`,
/// which gmpxx has no overload for). The size is now converted to the result's
/// type, the one `nat` is mapped to: `static_cast<mpz_class>(l.size())` here.
/// Found by cranefuzz (round 46, FZ_GMP modes, about 200 failures).

#include <deque>
#include <gmpxx.h>

struct DequeLengthGmp {
  static mpz_class f(const mpz_class &n, const std::deque<mpz_class> &l);
  static inline const mpz_class t = f((4_mpz), [](auto _a0, auto _a1) {
    _a1.push_front(_a0);
    return _a1;
  }((1_mpz), [](auto _a0, auto _a1) {
    _a1.push_front(_a0);
    return _a1;
  }((2_mpz), std::deque<mpz_class>{})));
  static inline const mpz_class u =
      static_cast<mpz_class>([](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }((1_mpz), [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }((2_mpz), [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }((3_mpz), std::deque<mpz_class>{}))).size());
};
