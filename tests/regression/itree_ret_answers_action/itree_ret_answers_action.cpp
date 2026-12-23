#include "itree_ret_answers_action.h"

crane::fn<uint64_t(std::monostate)> ItreeRetAnswersAction::mk(uint64_t n) {
  std::cout << "m";
  return [=](std::monostate) {
    std::cout << "a";
    return n;
  };
}

uint64_t ItreeRetAnswersAction::t() {
  crane::fn<uint64_t(std::monostate)> a = mk(3);
  uint64_t x = a(std::monostate{});
  uint64_t y = a(std::monostate{});
  return x + y;
}

uint64_t ItreeRetAnswersAction::t_both() {
  auto [a, m] = both<uint64_t, crane::fn<uint64_t(std::monostate)>>(
      [](std::monostate) { return UINT64_C(1); },
      [](std::monostate) {
        return [](std::monostate) {
          std::cout << "z";
          return UINT64_C(5);
        };
      });
  uint64_t x = m(std::monostate{});
  return a + x;
}
