#include "prim_float.h"

double PrimFloat::test_add(double x, double x0) { return x + x0; }

double PrimFloat::test_sub(double x, double x0) { return x - x0; }

double PrimFloat::test_mul(double x, double x0) { return x * x0; }

double PrimFloat::test_div(double x, double x0) { return x / x0; }

double PrimFloat::test_opp(double x) { return -x; }

double PrimFloat::test_abs(double x) { return std::abs(x); }

double PrimFloat::test_sqrt(double x) { return std::sqrt(x); }

bool PrimFloat::test_eqb(double x, double x0) { return x == x0; }

bool PrimFloat::test_ltb(double x, double x0) { return x < x0; }

bool PrimFloat::test_leb(double x, double x0) { return x <= x0; }

double PrimFloat::test_of_uint63(int64_t x) { return double(x); }
