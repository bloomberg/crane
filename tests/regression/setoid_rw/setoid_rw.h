#pragma once
/// @file

#include <cstdint>

struct SetoidRw {
  static uint64_t mod3(uint64_t n);
  static uint64_t classify_mod3(uint64_t n);
  static uint64_t add_mod3(uint64_t x, uint64_t y);
  static inline const uint64_t test_mod3_0 = mod3(0);
  static inline const uint64_t test_mod3_5 = mod3(5);
  static inline const uint64_t test_mod3_9 = mod3(9);
  static inline const uint64_t test_classify_6 = classify_mod3(6);
  static inline const uint64_t test_classify_7 = classify_mod3(7);
  static inline const uint64_t test_add_mod3 = add_mod3(5, 7);
};
