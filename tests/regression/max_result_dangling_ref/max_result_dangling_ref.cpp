#include "max_result_dangling_ref.h"

uint64_t MaxResultDanglingRef::f(uint64_t a, uint64_t b) {
  return std::sub_sat<uint64_t>(std::max(a + 1, b + 2), UINT64_C(1));
}

uint64_t MaxResultDanglingRef::g(uint64_t a, uint64_t b) {
  auto _once1 = std::max(b, UINT64_C(1));
  return _once1 != 0 ? a % _once1 : a;
}
