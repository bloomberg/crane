#include "answered_function_returns_action_early.h"

uint64_t AnsweredFunctionReturnsActionEarly::t() {
  crane::fn<crane::fn<std::monostate()>(uint64_t)> g =
      gen<crane::fn<std::monostate()>>(
          []() {
            std::cout << "q";
            return std::monostate{};
          },
          2);
  g(UINT64_C(1))();
  g(UINT64_C(2))();
  return 1;
}
