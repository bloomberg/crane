#pragma once
/// @file

#include <cstdint>

struct BcdDigitUpperBound {
  static bool is_bcd_digitb(uint64_t n);
  static inline const uint64_t t =
      (is_bcd_digitb(7) ? UINT64_C(1) : UINT64_C(0)) +
      (is_bcd_digitb(12) ? UINT64_C(1) : UINT64_C(0));
};
