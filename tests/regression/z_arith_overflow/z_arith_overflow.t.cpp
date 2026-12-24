// Z maps to int64_t (Mapping.Std.ZInt): a result past its range wraps
// modulo 2^64. Use Mapping.ZGMP for exact results.
#include <z_arith_overflow.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  auto big = ZArithOverflow::big_z;
  std::cout << "big_z = " << big << std::endl;
  assert(big == INT64_C(3100000000));

  // Rocq: 9610000000000000000. int64_t: that minus 2^64.
  auto product = ZArithOverflow::overflow_mul;
  std::cout << "overflow_mul = " << product << std::endl;
  assert(product == INT64_C(-8836744073709551616));

  auto pos = ZArithOverflow::is_positive;
  std::cout << "is_positive = " << pos << std::endl;
  assert(pos == false);

  // Rocq: 16000000000000000000. int64_t: that minus 2^64.
  assert(ZArithOverflow::near_max_sq == INT64_C(-2446744073709551616));
  assert(ZArithOverflow::neg_big == INT64_C(-4000000000));
  assert(ZArithOverflow::neg_sq == INT64_C(-2446744073709551616));

  return 0;
}
