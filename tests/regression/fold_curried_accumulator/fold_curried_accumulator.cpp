#include "fold_curried_accumulator.h"

uint64_t FoldCurriedAccumulator::g(const List<uint64_t> &l, uint64_t l0,
                                   uint64_t a0) {
  return l.template fold_left<crane::fn<uint64_t(uint64_t, uint64_t)>>(
      [](crane::fn<uint64_t(uint64_t, uint64_t)> acc, uint64_t e) {
        return [=, acc = std::move(acc)](uint64_t x, uint64_t y) {
          return acc(y, x + e);
        };
      },
      [](uint64_t x, uint64_t) { return x; })(l0, a0);
}
