#pragma once
/// @file
/// Crane bug, found adding LIMIT to qedb: under `Mapping.ZGMP`, whose `nat` is
/// `mpz_class`, `Z.to_nat` was mapped to a conversion clamped at `UINT_MAX`
/// through `get_ui`, so `Z.to_nat 5000000000` was 4294967295, not 5000000000.
/// `N.to_nat` and `Pos.to_nat` in `Mapping.NGMP` clamped the same way, and
/// `nat_of_int` in `Mapping.NatGMP` built an `mpz_class` from an `int64_t`, a
/// constructor call gmpxx finds ambiguous where `int64_t` is `long long`
/// (macOS). Both sides are arbitrary precision, so the conversions are now
/// exact: `Z.to_nat` is the value itself for a non-negative `z` and 0
/// otherwise, `N.to_nat` and `Pos.to_nat` are the value itself, and
/// `nat_of_int` goes through `long`, which holds every `int`.

#include <cstdint>
#include <gmpxx.h>

struct ZToNatSaturatesGmp {
  static inline const mpz_class m =
      ((5000000000_mpz) < 0 ? mpz_class(0) : mpz_class((5000000000_mpz)));
  static inline const mpz_class z64 =
      ((18446744073709551617_mpz) < 0 ? mpz_class(0)
                                      : mpz_class((18446744073709551617_mpz)));
  static inline const mpz_class zneg = (
      (-18446744073709551617_mpz) < 0 ? mpz_class(0)
                                      : mpz_class((-18446744073709551617_mpz)));
  static inline const mpz_class n32 = mpz_class((5000000000_mpz));
  static inline const mpz_class n64 = mpz_class((18446744073709551621_mpz));
  static inline const mpz_class p32 = mpz_class((5000000003_mpz));
  static inline const mpz_class p64 = mpz_class((18446744073709551623_mpz));
  static inline const mpz_class round_trip = mpz_class(
      (18446744073709551617_mpz) < 0 ? mpz_class(0)
                                     : mpz_class((18446744073709551617_mpz)));
  static inline const mpz_class of_int =
      mpz_class(static_cast<long>(INT64_C(5000000000)));
};
