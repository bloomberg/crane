#include "let_bound_action_performed_once.h"

uint64_t LetBoundActionPerformedOnce::twice() {
  crane::fn<void(std::monostate)> act = [](std::monostate) {
    std::cout << "x";
    return std::monostate{};
  };
  act(std::monostate{});
  act(std::monostate{});
  return 1;
}

uint64_t LetBoundActionPerformedOnce::never() {
  return choose(
      [](std::monostate) {
        std::cout << "x";
        return UINT64_C(1);
      },
      false);
}

uint64_t LetBoundActionPerformedOnce::after() {
  crane::fn<void(std::monostate)> act = [](std::monostate) {
    std::cout << "x";
    return std::monostate{};
  };
  std::cout << "y";
  act(std::monostate{});
  return 2;
}
