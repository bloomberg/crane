#include "function_answering_unit_action_in_list.h"

uint64_t FunctionAnsweringUnitActionInList::t() {
  crane::fn<std::monostate(uint64_t)> g =
      chain<crane::fn<std::monostate(uint64_t)>>(
          List<crane::fn<crane::fn<std::monostate(uint64_t)>(
              crane::fn<std::monostate(uint64_t)>)>>::cons(
              [](crane::fn<std::monostate(uint64_t)>) {
                return [](uint64_t) {
                  std::cout << "a";
                  return std::monostate{};
                };
              },
              List<crane::fn<crane::fn<std::monostate(uint64_t)>(
                  crane::fn<std::monostate(uint64_t)>)>>::nil()),
          [](uint64_t) { return std::monostate{}; });
  g(UINT64_C(1));
  g(UINT64_C(2));
  return 1;
}
