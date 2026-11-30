#include "st_local_fix_return.h"

void StLocalFixReturn::v2(std::shared_ptr<uint64_t> p, uint64_t i) {
  [&]() -> void {
    if (i < 5) {
      auto h3 = [](uint64_t k4, uint64_t) -> uint64_t {
        // Loop replaces the tail recursion: each recursive call updates the
        // loop variables.
        while (true) {
          if (k4 <= 0) {
            return;
          }
          uint64_t km8 = k4 - 1;
          k4 = km8;
        }
      };
      uint64_t y12 = h3(UINT64_C(3), i);
      *p.get() = y12;
      return;
    }
    return;
  }();
}
