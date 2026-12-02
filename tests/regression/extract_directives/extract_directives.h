#pragma once
/// @file

#include <cstdint>
#include <stdexcept>

struct ExtractDirectives {
  static uint64_t offset(uint64_t base, uint64_t x);
  static uint64_t scale(uint64_t base, uint64_t x);
  static uint64_t transform(uint64_t base, uint64_t x);
  static uint64_t safe_pred(uint64_t n);
  static inline const uint64_t test_offset = offset(10, 5);
  static inline const uint64_t test_scale = scale(3, 4);
  static inline const uint64_t test_transform = transform(2, 3);
  static inline const uint64_t test_safe_pred = safe_pred(5);
  static uint64_t inner_add(uint64_t n, uint64_t m);
  static uint64_t inner_mul(uint64_t n, uint64_t m);
  static uint64_t outer_use(uint64_t a, uint64_t b);
  static inline const uint64_t test_inner = inner_add(3, 7);
  static inline const uint64_t test_outer = outer_use(4, 5);
};
