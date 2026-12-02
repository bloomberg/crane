#pragma once
/// @file

#include <cstdint>
#include <utility>

struct FixPartialAppEscape {
  static uint64_t count_bits(uint64_t x);
  static inline const uint64_t test_0 = count_bits(0);
  static inline const uint64_t test_1 = count_bits(1);
  static inline const uint64_t test_7 = count_bits(7);
  static inline const uint64_t test_255 = count_bits(255);
};
