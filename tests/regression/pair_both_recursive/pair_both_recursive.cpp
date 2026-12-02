#include "pair_both_recursive.h"

PairBothRecursive::t PairBothRecursive::wrap(const PairBothRecursive::t &acc) {
  return t::br(std::make_pair(acc, t::leaf(UINT64_C(0))));
}

uint64_t PairBothRecursive::size(const PairBothRecursive::t &x) {
  if (std::holds_alternative<PairBothRecursive::t::Leaf>(x.v())) {
    return 1;
  } else {
    const auto &[p] = std::get<PairBothRecursive::t::Br>(x.v());
    const auto &[a, b] = *p;
    return size(a) + size(b);
  }
}
