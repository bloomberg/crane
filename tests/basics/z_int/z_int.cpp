#include "z_int.h"

int64_t ZIntTest::add_test(int64_t x, int64_t y) {
  return static_cast<int64_t>(static_cast<uint64_t>(x) +
                              static_cast<uint64_t>(y));
}

int64_t ZIntTest::mul_test(int64_t x, int64_t y) {
  return static_cast<int64_t>(static_cast<uint64_t>(x) *
                              static_cast<uint64_t>(y));
}

int64_t ZIntTest::sub_test(int64_t m, int64_t n) {
  return static_cast<int64_t>(static_cast<uint64_t>(m) -
                              static_cast<uint64_t>(n));
}

int64_t ZIntTest::abs_test(int64_t z) {
  return z < 0 ? static_cast<int64_t>(-static_cast<uint64_t>(z)) : z;
}

int64_t ZIntTest::opp_test(int64_t x) {
  return static_cast<int64_t>(-static_cast<uint64_t>(x));
}

bool ZIntTest::eqb_test(int64_t x, int64_t y) { return x == y; }

bool ZIntTest::ltb_test(int64_t x, int64_t y) { return x < y; }

bool ZIntTest::leb_test(int64_t x, int64_t y) { return x <= y; }

int64_t ZIntTest::z_sign(int64_t z) {
  if (z == 0) {
    return 0;
  }
  if (z > 0) {
    return 1;
  }
  return -1;
}
