#include "nat_mod_zero.h"

uint64_t NatModZero::my_mod(uint64_t x, uint64_t y) {
  return y != 0 ? x % y : x;
}

std::pair<uint64_t, uint64_t> NatModZero::divmod(uint64_t a, uint64_t b) {
  return std::make_pair(b != 0 ? a / b : 0, b != 0 ? a % b : a);
}
