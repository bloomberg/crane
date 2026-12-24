#pragma once
/// @file

#include <cstdint>

/// `Z.mul` past `INT64_MAX` under `Mapping.Std.ZInt`, which maps `Z` to
/// `int64_t`. `3100000000 * 3100000000` (about `9.6 * 10^18`) and
/// `4000000000 * 4000000000` (`1.6 * 10^19`) exceed `INT64_MAX` (about
/// `9.22 * 10^18`), so the exact results do not fit. ZInt multiplies in
/// `uint64_t` and casts back, so they wrap modulo `2^64` (two's complement),
/// deterministically and without undefined behaviour (the comment above
/// `z_add_mapping` in theories/Mapping/ZIntDefs.v), here to negative values.
/// This test pins the wrapped values. A program that needs the exact results
/// maps `Z` with `Mapping.ZGMP`.
struct ZArithOverflow {
  static inline const int64_t big_z = INT64_C(3100000000);
  /// `9610000000000000000` in Rocq; wraps to `-8836744073709551616`.
  static inline const int64_t overflow_mul = static_cast<int64_t>(
      static_cast<uint64_t>(big_z) * static_cast<uint64_t>(big_z));
  /// `true` in Rocq; `false` after the wrap.
  static inline const bool is_positive = INT64_C(0) < overflow_mul;
  /// `16000000000000000000` in Rocq; wraps to `-2446744073709551616`.
  static inline const int64_t near_max = INT64_C(4000000000);
  static inline const int64_t near_max_sq = static_cast<int64_t>(
      static_cast<uint64_t>(near_max) * static_cast<uint64_t>(near_max));
  /// The same product of two negatives wraps to the same value.
  static inline const int64_t neg_big =
      static_cast<int64_t>(-static_cast<uint64_t>(INT64_C(4000000000)));
  static inline const int64_t neg_sq = static_cast<int64_t>(
      static_cast<uint64_t>(neg_big) * static_cast<uint64_t>(neg_big));
};
