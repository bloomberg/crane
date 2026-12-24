// Z maps to int64_t (Mapping.Std.ZInt): a result past its range wraps
// modulo 2^64. Use Mapping.ZGMP for exact results.
#include <z_div_min.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  auto imin = ZDivMin::int64_min;
  std::cout << "int64_min = " << imin << std::endl;
  assert(imin == INT64_MIN);

  // Rocq: 2^63. int64_t: wraps to INT64_MIN.
  auto d = ZDivMin::div_min_neg1;
  std::cout << "div_min_neg1 = " << d << std::endl;
  assert(d == INT64_MIN);
  assert(ZDivMin::div_is_positive == false);

  // Exact: 0.
  auto m = ZDivMin::mod_min_neg1;
  std::cout << "mod_min_neg1 = " << m << std::endl;
  assert(m == 0);

  // Rocq: 2^63. int64_t: wraps to INT64_MIN.
  auto o = ZDivMin::opp_min;
  std::cout << "opp_min = " << o << std::endl;
  assert(o == INT64_MIN);

  auto opos = ZDivMin::opp_is_positive;
  std::cout << "opp_is_positive = " << opos << std::endl;
  assert(opos == false);

  return 0;
}
