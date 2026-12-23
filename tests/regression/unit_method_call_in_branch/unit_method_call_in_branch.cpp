#include "unit_method_call_in_branch.h"

uint64_t UnitMethodCallInBranch::t(bool c) {
  when(true, [=]() -> std::monostate {
    if (c) {
      l_out::log("a");
      return std::monostate{};
    }
    rep(3, []() {
      std::cout << "b";
      return std::monostate{};
    });
    return std::monostate{};
  });
  return 1;
}
