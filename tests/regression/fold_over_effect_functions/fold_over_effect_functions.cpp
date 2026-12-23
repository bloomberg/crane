#include "fold_over_effect_functions.h"

uint64_t
FoldOverEffectFunctions::run_all(const List<crane::fn<uint64_t(uint64_t)>> &l,
                                 uint64_t n) {
  return l.template fold_left<crane::fn<uint64_t()>>(
      [](crane::fn<uint64_t()> m, crane::fn<uint64_t(uint64_t)> f) {
        return [=, f = std::move(f), m = std::move(m)]() {
          uint64_t _bind_result = m();
          return f(_bind_result);
        };
      },
      [=]() { return n; })();
}

uint64_t FoldOverEffectFunctions::t() {
  return run_all(
      List<crane::fn<uint64_t(uint64_t)>>::cons(
          [](uint64_t n) {
            std::cout << "x";
            return n + 1;
          },
          List<crane::fn<uint64_t(uint64_t)>>::cons(
              [](uint64_t n) {
                std::cout << "y";
                return n * 2;
              },
              List<crane::fn<uint64_t(uint64_t)>>::nil())),
      3);
}
