#include "let_bound_action_performed_once.h"

uint64_t LetBoundActionPerformedOnce::twice() {
  crane::fn<void()> act = []() { std::cout << "x"; };
  act();
  act();
  return 1;
}

uint64_t LetBoundActionPerformedOnce::never() {
  return choose(
      []() {
        std::cout << "x";
        return UINT64_C(1);
      },
      false);
}

uint64_t LetBoundActionPerformedOnce::after() {
  crane::fn<void()> act = []() { std::cout << "x"; };
  std::cout << "y";
  act();
  return 2;
}
