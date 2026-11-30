#include "fold_curried_accumulator.h"

uint64_t FoldCurriedAccumulator::g(const List<uint64_t> &l, uint64_t x0_,
                                   uint64_t x1_) {
  return l.template fold_left<crane::fn<uint64_t(uint64_t, uint64_t)>>(
      [](crane::fn<uint64_t(uint64_t, uint64_t)> acc, uint64_t e) {
        return [=, acc = std::move(acc)](uint64_t x,
                                         uint64_t y) { return acc(y, x + e); };
      },
      [](uint64_t x, uint64_t) { return x; })(x0_, x1_);
}
