#pragma once
/// @file

#include <cstdint>

struct Int63Arith {
  static constexpr int64_t i_zero = INT64_C(0);
  static constexpr int64_t i_one = INT64_C(1);
  static inline const int64_t i_add = 30;
  static inline const int64_t i_mul = 42;
  static inline const int64_t i_sub = 42;
  static constexpr bool i_eqb_true = true;
  static inline const bool i_eqb_false = false;
  static inline const bool i_ltb_true = true;
  static inline const bool i_ltb_false = false;
  static constexpr bool i_leb_true = true;
  static inline const bool i_leb_false = false;
  static int64_t i_abs(int64_t x);
  static inline const int64_t test_abs_pos = i_abs(INT64_C(42));
  static inline const int64_t test_abs_neg =
      i_abs(INT64_C(9223372036854775766));
};
