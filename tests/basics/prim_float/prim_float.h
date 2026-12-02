#pragma once
/// @file

#include <cmath>
#include <cstdint>

struct PrimFloat {
  static inline const double f_zero = 0x0p+0;
  static inline const double f_one = 0x1p+0;
  static inline const double f_neg_one = -0x1p+0;
  static double test_add(double x, double x0);
  static double test_sub(double x, double x0);
  static double test_mul(double x, double x0);
  static double test_div(double x, double x0);
  static double test_opp(double x);
  static double test_abs(double x);
  static double test_sqrt(double x);
  static bool test_eqb(double x, double x0);
  static bool test_ltb(double x, double x0);
  static bool test_leb(double x, double x0);
  static double test_of_uint63(int64_t x);
};
