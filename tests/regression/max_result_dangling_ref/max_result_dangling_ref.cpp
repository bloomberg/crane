#include "max_result_dangling_ref.h"

uint64_t MaxResultDanglingRef::f(uint64_t a, uint64_t b) {
  return crane::saturating_sub<uint64_t>(std::max(a + 1, b + 2), 1);
}

uint64_t MaxResultDanglingRef::g(uint64_t a, uint64_t b) {
  uint64_t max1 = std::max(b, UINT64_C(1));
  return max1 != 0 ? a % max1 : a;
}
