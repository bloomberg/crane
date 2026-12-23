#include "fold_step_recursive_unit_action.h"

crane::fn<std::monostate()>
FoldStepRecursiveUnitAction::p(uint64_t n, const List<uint64_t> &l) {
  if (n == 0) {
    return []() {
      std::cout << "z";
      return std::monostate{};
    };
  }
  uint64_t k = n - 1;
  return foldM<uint64_t, crane::fn<std::monostate()>>(
      [=](crane::fn<std::monostate()>, uint64_t) {
        return p(k, List<uint64_t>::nil());
      },
      l.template map<uint64_t>([](uint64_t x) { return x + 1; }),
      []() { return std::monostate{}; });
}

uint64_t FoldStepRecursiveUnitAction::t() {
  crane::fn<std::monostate()> m =
      p(1, List<uint64_t>::cons(1, List<uint64_t>::nil()));
  m();
  return 1;
}
