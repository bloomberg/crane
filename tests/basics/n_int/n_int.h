#pragma once
/// @file

#include "saturating.h"
#include <numeric>

/// Every definitions and early properties about positive numbers are placed in
/// a module `Pos` for qualification purpose.
struct Pos {
  static unsigned int add_carry(unsigned int x, unsigned int y);
};

struct NIntTest {
  static unsigned int add_test(unsigned int n, unsigned int m);
  static unsigned int mul_test(unsigned int n, unsigned int m);
  static unsigned int sub_test(unsigned int n, unsigned int m);
  static unsigned int div_test(unsigned int a, unsigned int b);
  static bool eqb_test(unsigned int n, unsigned int m);
  static bool ltb_test(unsigned int x, unsigned int y);
  static bool leb_test(unsigned int x, unsigned int y);
  static unsigned int succ_test(unsigned int n);
  static unsigned int pred_test(unsigned int n);
  static unsigned int double_test(unsigned int n);
  static constexpr unsigned int zero_val = 0;
  static constexpr unsigned int five_val = 5;
  static constexpr unsigned int big_val = 1000;
  static bool is_zero(unsigned int n);
  static unsigned int pos_add(unsigned int x, unsigned int y);
  static unsigned int pos_succ(unsigned int x);
};
