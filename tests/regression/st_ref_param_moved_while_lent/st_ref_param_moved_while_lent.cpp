#include "st_ref_param_moved_while_lent.h"

uint64_t STRefParamMovedWhileLent::g1(const std::shared_ptr<uint64_t> &p) {
  auto h2 = [](uint64_t k, std::shared_ptr<uint64_t> p5,
               std::shared_ptr<uint64_t> p6) -> uint64_t {
    // Tail recursion as a loop.
    std::shared_ptr<uint64_t> cur_p6 = std::move(p6);
    std::shared_ptr<uint64_t> cur_p5 = std::move(p5);
    while (k != 0) {
      auto h9_impl = [&](auto &_self_h9, uint64_t j,
                         const std::shared_ptr<uint64_t> &p12) -> uint64_t {
        if (j == 0) {
          return 7;
        } else {
          uint64_t j_ = j - 1;
          uint64_t x = *cur_p5;
          *p12 = x;
          uint64_t w = _self_h9(_self_h9, j_, p12);
          *cur_p6 = w;
          return w;
        }
      };
      auto h9 =
          [&](uint64_t j, const std::shared_ptr<uint64_t> &p12) -> uint64_t {
            return h9_impl(h9_impl, j, p12);
          };
      h9(UINT64_C(4), cur_p5);
      std::shared_ptr<uint64_t> _next_p6 = cur_p5;
      std::shared_ptr<uint64_t> _next_p5 = cur_p6;
      --k;
      cur_p6 = std::move(_next_p6);
      cur_p5 = std::move(_next_p5);
    }
    return 0;
  };
  uint64_t y = h2(UINT64_C(3), p, p);
  uint64_t x = *p;
  return x + y;
}
