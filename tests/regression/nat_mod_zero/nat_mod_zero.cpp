#include "nat_mod_zero.h"

uint64_t NatModZero::my_mod(uint64_t x0_, uint64_t x1_) {
  return (x1_ ? x0_ % x1_ : x0_);
}

std::pair<uint64_t, uint64_t> NatModZero::divmod(uint64_t a, uint64_t b) {
  return std::make_pair((b ? a / b : 0), (b ? a % b : a));
}
