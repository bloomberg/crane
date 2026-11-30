#pragma once
/// @file

#include <cstdint>

/// Every definitions and early properties about binary integers
/// are placed in a module `Z` for qualification purpose.
struct Z {};

struct ZAbsMin {
  /// In Rocq, <tt>Z\.abs</tt> is total: <tt>Z\.abs z</tt> is always
  /// non-negative.
  /// ZInt maps <tt>Z\.abs</tt> to `std::abs(%a0)` (from \<cstdlib\>).
  /// But `std::abs(INT64_MIN)` is undefined behavior in C++
  /// because `-INT64_MIN` cannot be represented as `int64_t`.
  static int64_t my_abs(int64_t x0_);
  /// Construct INT64_MIN = -2^63 via INT64_MAX + 1 negated.
  static inline const int64_t neg_max = INT64_C(-9223372036854775807);
  static inline const int64_t int64_min =
      static_cast<int64_t>(static_cast<uint64_t>(neg_max) - 1);
  /// In Rocq, this is 9223372036854775808 (positive).
  /// In C++, std::abs(INT64_MIN) is UB — typically returns INT64_MIN.
  static inline const int64_t abs_of_min =
      (int64_min < 0 ? static_cast<int64_t>(-static_cast<uint64_t>(int64_min))
                     : int64_min);
  /// Should always be true for Z.abs, but fails in C++.
  static bool is_nonneg(int64_t x);
};
