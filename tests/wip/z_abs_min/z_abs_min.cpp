#include "z_abs_min.h"

int64_t ZAbsMin::my_abs(int64_t z) {
  return z < 0 ? static_cast<int64_t>(-static_cast<uint64_t>(z)) : z;
}

bool ZAbsMin::is_nonneg(int64_t x) {
  return INT64_C(0) <=
         (x < 0 ? static_cast<int64_t>(-static_cast<uint64_t>(x)) : x);
}
