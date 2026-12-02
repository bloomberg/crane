#include "cps_closure_chain.h"

uint64_t CpsClosureChain::tree_sum_cps(const CpsClosureChain::tree &t,
                                       const crane::fn<uint64_t(uint64_t)> &k) {
  if (std::holds_alternative<CpsClosureChain::tree::Leaf>(t.v())) {
    return k(UINT64_C(0));
  } else {
    const auto &[l, n, r] = std::get<CpsClosureChain::tree::Node>(t.v());
    const CpsClosureChain::tree &l_value = *l;
    const CpsClosureChain::tree &r_value = *r;
    return tree_sum_cps(
        l_value, [=, k = k, r_value = r_value](uint64_t left_sum) {
          return tree_sum_cps(r_value, [=, k = k](uint64_t right_sum) {
            return k(left_sum + n + right_sum);
          });
        });
  }
}

uint64_t CpsClosureChain::tree_sum(const CpsClosureChain::tree &t) {
  return tree_sum_cps(t, [](uint64_t x) { return x; });
}

CpsClosureChain::tree CpsClosureChain::build_left(uint64_t n) {
  if (n == 0) {
    return tree::leaf();
  }
  uint64_t n_ = n - 1;
  return tree::node(build_left(n_), n, tree::leaf());
}

CpsClosureChain::tree CpsClosureChain::build_right(uint64_t n) {
  if (n == 0) {
    return tree::leaf();
  }
  uint64_t n_ = n - 1;
  return tree::node(tree::leaf(), n, build_right(n_));
}

CpsClosureChain::tree CpsClosureChain::build_balanced(uint64_t n) {
  if (n == 0) {
    return tree::leaf();
  }
  uint64_t n_ = n - 1;
  return tree::node(build_balanced(n_), n, build_balanced(n_));
}

uint64_t CpsClosureChain::tree_fold_cps(
    const CpsClosureChain::tree &t, uint64_t base,
    const crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)> &combine,
    const crane::fn<uint64_t(uint64_t)> &k) {
  if (std::holds_alternative<CpsClosureChain::tree::Leaf>(t.v())) {
    return k(base);
  } else {
    const auto &[l, n, r] = std::get<CpsClosureChain::tree::Node>(t.v());
    const CpsClosureChain::tree &l_value = *l;
    const CpsClosureChain::tree &r_value = *r;
    return tree_fold_cps(
        l_value, base, combine,
        [=, combine = combine, k = k, r_value = r_value](uint64_t left_result) {
          return tree_fold_cps(
              r_value, base, combine,
              [=, combine = combine, k = k](uint64_t right_result) {
                return k(combine(left_result, n, right_result));
              });
        });
  }
}
