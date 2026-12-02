#include "fold_closure_accum.h"

uint64_t FoldClosureAccum::tree_sum(const FoldClosureAccum::tree &t) {
  if (std::holds_alternative<FoldClosureAccum::tree::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[l, v, r] = std::get<FoldClosureAccum::tree::Node>(t.v());
    return tree_sum(*l) + v + tree_sum(*r);
  }
}

uint64_t
FoldClosureAccum::compose_adders(const List<FoldClosureAccum::tree> &trees,
                                 uint64_t l) {
  return trees.template fold_right<crane::fn<uint64_t(uint64_t)>>(
      [](FoldClosureAccum::tree t, crane::fn<uint64_t(uint64_t)> acc) {
        return [=, acc = std::move(acc), t = std::move(t)](uint64_t x) {
          return acc(x) + tree_sum(t);
        };
      },
      [](uint64_t x) { return x; })(l);
}
