#include "nat_sub_saturating_name.h"

uint64_t NatSubSaturatingName::monus(uint64_t n, uint64_t m) {
  return crane::saturating_sub(n, m);
}
