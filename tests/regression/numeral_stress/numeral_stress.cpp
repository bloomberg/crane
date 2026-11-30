#include "numeral_stress.h"

uint64_t NumeralStress::count_from(uint64_t n, uint64_t target) {
  if (n <= 0) {
    return 0;
  }
  uint64_t n_ = n - 1;
  if (n == target) {
    return n;
  }
  return count_from(n_, target);
}

bool NumeralStress::check_range(uint64_t n) {
  return ((10 <= n) && (n <= 100));
}

int64_t NumeralStress::mixed_arith(uint64_t n) {
  return static_cast<int64_t>(static_cast<uint64_t>(static_cast<int64_t>(n)) +
                              100);
}
