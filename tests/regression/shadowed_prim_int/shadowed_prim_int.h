#pragma once
/// @file
/// A primitive integer literal is spelled through the mapping of the primitive
/// type itself, whatever the short name `int_` means where the extraction
/// command runs. Here a user's own `int_`, declared after `PrimInt63` is
/// imported and mapped to a narrower C++ type, shadows the primitive one: a
/// literal spelled through it would be cast to `int8_t`, and `300` would come
/// out as `44`.

#include <cstdint>

struct ShadowedPrimInt {
  static constexpr int64_t big = INT64_C(300);
  static inline const int64_t sum = static_cast<int64_t>(
      (static_cast<uint64_t>(big) + 1) & UINT64_C(9223372036854775807));
};
