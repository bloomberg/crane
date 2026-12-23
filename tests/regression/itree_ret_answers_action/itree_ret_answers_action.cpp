#include "itree_ret_answers_action.h"

crane::fn<uint64_t()> ItreeRetAnswersAction::mk(uint64_t n) {
  std::cout << "m";
  return [=]() {
    std::cout << "a";
    return n;
  };
}

uint64_t ItreeRetAnswersAction::t() {
  crane::fn<uint64_t()> a = mk(3);
  uint64_t x = a();
  uint64_t y = a();
  return x + y;
}

uint64_t ItreeRetAnswersAction::t_both() {
  auto [a, m] =
      both<uint64_t, crane::fn<uint64_t()>>([]() { return UINT64_C(1); }, []() {
        return []() {
          std::cout << "z";
          return UINT64_C(5);
        };
      });
  uint64_t x = m();
  return a + x;
}
