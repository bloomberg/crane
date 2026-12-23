#include "itree_ret_answers_unit_action_aborts.h"

crane::fn<std::monostate()> ItreeRetAnswersUnitActionAborts::mk(uint64_t) {
  return []() {
    std::cout << "a";
    return std::monostate{};
  };
}

uint64_t ItreeRetAnswersUnitActionAborts::t() {
  crane::fn<std::monostate()> a = mk(3);
  a();
  a();
  return 1;
}
