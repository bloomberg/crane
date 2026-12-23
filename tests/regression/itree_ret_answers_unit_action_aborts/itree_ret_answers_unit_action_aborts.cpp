#include "itree_ret_answers_unit_action_aborts.h"

crane::fn<void(std::monostate)> ItreeRetAnswersUnitActionAborts::mk(uint64_t) {
  return [](std::monostate) {
    std::cout << "a";
    return std::monostate{};
  };
}

uint64_t ItreeRetAnswersUnitActionAborts::t() {
  crane::fn<void(std::monostate)> a = mk(3);
  a(std::monostate{});
  a(std::monostate{});
  return 1;
}
