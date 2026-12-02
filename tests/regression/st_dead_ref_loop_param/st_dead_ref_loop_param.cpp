#include "st_dead_ref_loop_param.h"

uint64_t st_1() {
  std::pair<uint64_t, uint64_t> r0 = std::make_pair(UINT64_C(2), UINT64_C(1));
  auto h = [](uint64_t k, uint64_t) -> uint64_t {
    // Tail recursion as a loop.
    while (k != 0) {
      --k;
    }
    return 5;
  };
  uint64_t y = h(UINT64_C(4), UINT64_C(1));
  auto [a, b] = r0;
  return y * 10 + a + b;
}
