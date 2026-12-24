#pragma once
/// @file

#include <cstdint>

/// `Z.div`, `Z.modulo` and `Z.opp` at `-2^63` under `Mapping.Std.ZInt`, which
/// maps `Z` to `int64_t`. `Z.div (-2^63) (-1)` and `Z.opp (-2^63)` are `2^63`,
/// one past `INT64_MAX`, so the exact results do not fit. ZInt negates in
/// `uint64_t` and casts back (`Z.div` and `Z.modulo` special-case a `-1`
/// divisor), so both wrap modulo `2^64` to `-2^63`, deterministically and
/// without undefined behaviour (the comment above `z_add_mapping` in
/// theories/Mapping/ZIntDefs.v); `Z.modulo (-2^63) (-1)` is `0` exactly. This
/// test pins the wrapped values. A program that needs the exact results maps
/// `Z` with `Mapping.ZGMP`.
struct ZDivMin {
  /// `-2^63`, built without a literal out of `int64_t`'s range.
  static inline const int64_t neg_max = INT64_C(-9223372036854775807);
  static inline const int64_t int64_min =
      static_cast<int64_t>(static_cast<uint64_t>(neg_max) - 1);
  /// `2^63` in Rocq; wraps to `-2^63`.
  static inline const int64_t div_min_neg1 =
      [](int64_t _a, int64_t _b) -> int64_t {
        if (_b == 0) return INT64_C(0);
        if (_b == -1) return static_cast<int64_t>(-static_cast<uint64_t>(_a));
        int64_t _q = _a / _b;
        int64_t _r = _a % _b;
        if (_r != 0 && ((_r < 0) != (_b < 0))) return _q - 1;
        return _q;
      }(int64_min, INT64_C(-1));
  /// `true` in Rocq; `false` after the wrap.
  static inline const bool div_is_positive = INT64_C(0) < div_min_neg1;
  /// `0`, exact.
  static inline const int64_t mod_min_neg1 =
      [](int64_t _a, int64_t _b) -> int64_t {
        if (_b == 0) return _a;
        if (_b == -1) return INT64_C(0);
        int64_t _r = _a % _b;
        if (_r != 0 && ((_r < 0) != (_b < 0))) return _r + _b;
        return _r;
      }(int64_min, INT64_C(-1));
  /// `2^63` in Rocq; wraps to `-2^63`.
  static inline const int64_t opp_min =
      static_cast<int64_t>(-static_cast<uint64_t>(int64_min));
  static inline const bool opp_is_positive = INT64_C(0) < opp_min;
};
