#include "closure_chain.h"

uint64_t ClosureChain::tree_sum(const ClosureChain::tree &t) {
  if (std::holds_alternative<ClosureChain::tree::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[l, v, r] = std::get<ClosureChain::tree::Node>(t.v());
    return tree_sum(*l) + v + tree_sum(*r);
  }
}

uint64_t ClosureChain::make_chain(uint64_t n, const ClosureChain::tree &t,
                                  uint64_t x) {
  if (n == 0) {
    return tree_sum(t) + x;
  }
  uint64_t n_ = n - 1;
  return make_chain(n_, t, x + 1);
}
