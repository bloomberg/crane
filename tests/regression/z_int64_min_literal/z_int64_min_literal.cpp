#include "z_int64_min_literal.h"

bool ZInt64MinLiteral::is_min(int64_t x) {
  return x == (INT64_C(-9223372036854775807) - 1);
}

int64_t ZInt64MinLiteral::above_min(int64_t x) {
  return static_cast<int64_t>(static_cast<uint64_t>(x) -
                              UINT64_C(9223372036854775808));
}
