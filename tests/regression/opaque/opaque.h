#pragma once
/// @file

#include <cstdint>
#include <stdexcept>

struct Opaque {
  static uint64_t safe_pred(uint64_t n);
  static uint64_t pred_of_succ(uint64_t n);
  static bool nat_eq_dec(uint64_t n, uint64_t x);
  static bool are_equal(uint64_t n, uint64_t m);
  static uint64_t bounded_add(uint64_t x, uint64_t x0, uint64_t x1);
  static inline const uint64_t test_safe_pred = safe_pred(5);
  static inline const uint64_t test_pred_succ = pred_of_succ(7);
  static inline const bool test_eq_true = are_equal(5, 5);
  static inline const bool test_eq_false = are_equal(3, 7);
};
