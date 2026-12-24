// Z maps to int64_t (Mapping.Std.ZInt): a result past its range wraps
// modulo 2^64. Use Mapping.ZGMP for exact results.
#include <z_abs_min.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  auto r1 = ZAbsMin::my_abs(INT64_C(-42));
  std::cout << "abs(-42) = " << r1 << std::endl;
  assert(r1 == 42);

  // Rocq: 2^63. int64_t: wraps to INT64_MIN.
  auto r2 = ZAbsMin::abs_of_min;
  std::cout << "abs_of_min = " << r2 << std::endl;
  assert(r2 == INT64_MIN);

  // Rocq: true. int64_t: abs(INT64_MIN) wraps negative, so false.
  auto r3 = ZAbsMin::is_nonneg(INT64_MIN);
  std::cout << "is_nonneg(INT64_MIN) = " << r3 << std::endl;
  assert(r3 == false);

  assert(ZAbsMin::is_nonneg(INT64_C(-7)) == true);
  return 0;
}
