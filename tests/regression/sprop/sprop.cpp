#include "sprop.h"

uint64_t SPropTest::guarded_pred(uint64_t n) {
  if (n == 0) {
    return 0;
  }
  uint64_t m = n - 1;
  return m;
}

uint64_t SPropTest::safe_div(uint64_t x, uint64_t y) {
  return y != 0 ? x / y : 0;
}
