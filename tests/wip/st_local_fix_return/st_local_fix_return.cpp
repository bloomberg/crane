#include "st_local_fix_return.h"

void StLocalFixReturn::v2(std::shared_ptr<uint64_t> p, uint64_t i) {
  {
    if (i < 5) {
      auto h3 = [&](uint64_t k4) -> uint64_t {
        uint64_t cur_acc5 = i;
        while (k4 != 0) {
          uint64_t x9 = *p;
          cur_acc5 = x9 + cur_acc5;
          --k4;
        }
        auto mul1 = cur_acc5 * i;
        return mul1 % UINT64_C(97);
      };
      uint64_t y12 = h3(UINT64_C(3));
      *p = y12;
    }
  }
}
