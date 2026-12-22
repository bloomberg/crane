#include "st_unused_bind_local_fix_param_werror.h"

uint64_t StUnusedBindLocalFixParamWerror::p() {
  uint64_t r = 0;
  std::vector<uint64_t> a(3, 9);
  if (false) {
    return 1;
  }
  uint64_t v = r;
  auto h = [](uint64_t k, uint64_t, uint64_t) -> uint64_t {
    while (k != 0) {
      --k;
    }
    return 9;
  };
  uint64_t y1 = h(UINT64_C(4), v, UINT64_C(1));
  uint64_t y2 = h(UINT64_C(4), y1, UINT64_C(1));
  uint64_t x = a[v % 3];
  if (UINT64_C(1) < std::min(x, y2)) {
    r = 2;
  } else {
    r = 3;
  }
  return y2;
}
