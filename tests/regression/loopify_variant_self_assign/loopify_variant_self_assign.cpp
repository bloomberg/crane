#include "loopify_variant_self_assign.h"

uint64_t LoopifyVariantSelfAssign::drain(
    uint64_t n, const LoopifyVariantSelfAssign::lst &l, uint64_t s) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  LoopifyVariantSelfAssign::lst _loop_l = l;
  while (true) {
    if (n <= 0) {
      return s;
    }
    uint64_t m = n - 1;
    if (std::holds_alternative<typename LoopifyVariantSelfAssign::lst::Nil>(
            _loop_l.v())) {
      return s;
    } else if (
        std::holds_alternative<typename LoopifyVariantSelfAssign::lst::One>(
            _loop_l.v())) {
      const auto &[a0] =
          std::get<typename LoopifyVariantSelfAssign::lst::One>(_loop_l.v());
      s = s + a0;
      _loop_l = lst::cons(a0, lst::one(a0 + 1));
      n = m;
    } else {
      const auto &[a0, a1] =
          std::get<typename LoopifyVariantSelfAssign::lst::Cons>(_loop_l.v());
      s = s + a0;
      _loop_l = LoopifyVariantSelfAssign::lst(*a1);
      n = m;
    }
  }
}

uint64_t LoopifyVariantSelfAssign::go(uint64_t n) {
  return drain(n, lst::one(UINT64_C(1)), UINT64_C(0));
}
