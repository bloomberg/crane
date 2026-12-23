#include "match_answering_unit_action_argument.h"

void MatchAnsweringUnitActionArgument::f(uint64_t n) {
  crane::fn<std::monostate()> m = orelse<crane::fn<std::monostate()>>(
      []() { return std::optional<crane::fn<std::monostate()>>(); },
      [=]() -> crane::fn<std::monostate()> {
        if (n == 0) {
          return []() { return std::monostate{}; };
        }
        return []() {
          std::cout << "b";
          return std::monostate{};
        };
      });
  m();
}

uint64_t MatchAnsweringUnitActionArgument::t() {
  f(1);
  return 1;
}
