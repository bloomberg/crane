#pragma once
/// @file

#include <cstdint>

/// Every definitions and early properties about binary integers
/// are placed in a module `Z` for qualification purpose.
struct Z {};

struct ZIntTest {
  static int64_t add_test(int64_t x0_, int64_t x1_);
  static int64_t mul_test(int64_t x0_, int64_t x1_);
  static int64_t sub_test(int64_t x0_, int64_t x1_);
  static int64_t abs_test(int64_t x0_);
  static int64_t opp_test(int64_t x0_);
  static bool eqb_test(int64_t x0_, int64_t x1_);
  static bool ltb_test(int64_t x0_, int64_t x1_);
  static bool leb_test(int64_t x0_, int64_t x1_);
  static constexpr int64_t zero_val = 0;
  static constexpr int64_t pos_val = 42;
  static constexpr int64_t neg_val = -7;
  static constexpr int64_t big_val = 1000;
  static int64_t z_sign(int64_t z);
};
