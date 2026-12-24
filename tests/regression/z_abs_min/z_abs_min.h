#pragma once
/// @file

#include <cstdint>

/// `Z.abs` at `-2^63` under `Mapping.Std.ZInt`, which maps `Z` to `int64_t`.
/// Rocq's `Z.abs (-2^63)` is `2^63`, one past `INT64_MAX`, so the exact result
/// does not fit. ZInt computes the negation in `uint64_t` and casts back, so it
/// wraps modulo `2^64` (two's complement), deterministically and without
/// undefined behaviour (the comment above `z_add_mapping` in
/// theories/Mapping/ZIntDefs.v): `Z.abs (-2^63)` is `-2^63`. This test pins the
/// wrapped values. A program that needs the exact results maps `Z` with
/// `Mapping.ZGMP`.
struct ZAbsMin {
  static int64_t my_abs(int64_t z);
  /// `-2^63`, built without a literal out of `int64_t`'s range.
  static inline const int64_t neg_max = INT64_C(-9223372036854775807);
  static inline const int64_t int64_min =
      static_cast<int64_t>(static_cast<uint64_t>(neg_max) - 1);
  /// `2^63` in Rocq; wraps to `-2^63`.
  static inline const int64_t abs_of_min =
      (int64_min < 0 ? static_cast<int64_t>(-static_cast<uint64_t>(int64_min))
                     : int64_min);
  /// Always `true` in Rocq; `false` at `-2^63` after the wrap.
  static bool is_nonneg(int64_t x);
};
