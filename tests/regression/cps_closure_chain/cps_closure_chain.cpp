#include "cps_closure_chain.h"

uint64_t CpsClosureChain::tree_sum_cps(const CpsClosureChain::tree &t,
                                       const crane::fn<uint64_t(uint64_t)> &k) {
  if (std::holds_alternative<typename CpsClosureChain::tree::Leaf>(t.v())) {
    return k(UINT64_C(0));
  } else {
    const auto &[a0, a1, a2] =
        std::get<typename CpsClosureChain::tree::Node>(t.v());
    const CpsClosureChain::tree &a0_value = *a0;
    const CpsClosureChain::tree &a2_value = *a2;
    return tree_sum_cps(
        a0_value, [=, a2_value = a2_value, k = k](uint64_t left_sum) {
          return tree_sum_cps(a2_value, [=, k = k](uint64_t right_sum) {
            return k(left_sum + a1 + right_sum);
          });
        });
  }
}

uint64_t CpsClosureChain::tree_sum(const CpsClosureChain::tree &t) {
  return tree_sum_cps(t, [](uint64_t x) { return x; });
}

CpsClosureChain::tree CpsClosureChain::build_left(uint64_t n) {
  if (n <= 0) {
    return tree::leaf();
  }
  uint64_t n_ = n - 1;
  return tree::node(build_left(n_), n, tree::leaf());
}

CpsClosureChain::tree CpsClosureChain::build_right(uint64_t n) {
  if (n <= 0) {
    return tree::leaf();
  }
  uint64_t n_ = n - 1;
  return tree::node(tree::leaf(), n, build_right(n_));
}

CpsClosureChain::tree CpsClosureChain::build_balanced(uint64_t n) {
  if (n <= 0) {
    return tree::leaf();
  }
  uint64_t n_ = n - 1;
  return tree::node(build_balanced(n_), n, build_balanced(n_));
}

uint64_t CpsClosureChain::tree_fold_cps(
    const CpsClosureChain::tree &t, uint64_t base,
    const crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)> &combine,
    const crane::fn<uint64_t(uint64_t)> &k) {
  if (std::holds_alternative<typename CpsClosureChain::tree::Leaf>(t.v())) {
    return k(base);
  } else {
    const auto &[a0, a1, a2] =
        std::get<typename CpsClosureChain::tree::Node>(t.v());
    const CpsClosureChain::tree &a0_value = *a0;
    const CpsClosureChain::tree &a2_value = *a2;
    return tree_fold_cps(a0_value, base, combine,
                         [=, a2_value = a2_value, combine = combine, k = k](
                             uint64_t left_result) {
                           return tree_fold_cps(
                               a2_value, base, combine,
                               [=, combine = combine, k = k](
                                   uint64_t right_result) {
                                 return k(
                                     combine(left_result, a1, right_result));
                               });
                         });
  }
}
