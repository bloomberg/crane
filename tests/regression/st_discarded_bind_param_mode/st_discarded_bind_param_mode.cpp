#include "st_discarded_bind_param_mode.h"

uint64_t StDiscardedBindParamMode::act() {
  auto h = [](uint64_t k, uint64_t) -> uint64_t {
    while (k != 0) {
      --k;
    }
    return 3;
  };
  uint64_t _x2 = h(UINT64_C(5), UINT64_C(1));
  auto g = [](uint64_t k, uint64_t) -> uint64_t {
    while (k != 0) {
      --k;
    }
    return 0;
  };
  g(UINT64_C(1), UINT64_C(0));
  return 1;
}
