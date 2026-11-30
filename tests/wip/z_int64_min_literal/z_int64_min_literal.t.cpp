#include <z_int64_min_literal.h>

#include <cassert>
#include <climits>
#include <cstdint>
#include <iostream>

int main() {
  assert(ZInt64MinLiteral::int64_min == INT64_MIN);
  assert(ZInt64MinLiteral::is_min(INT64_MIN));
  assert(!ZInt64MinLiteral::is_min(INT64_C(-9223372036854775807)));
  assert(ZInt64MinLiteral::above_min(INT64_C(-9223372036854775807)) == 1);
  std::cout << "All z_int64_min_literal tests passed!" << std::endl;
  return 0;
}
