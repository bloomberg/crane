#include "loopify_variant_self_assign.h"

uint64_t LoopifyVariantSelfAssign::drain(
    uint64_t n, const LoopifyVariantSelfAssign::lst &l, uint64_t s) {
  // Tail recursion as a loop.
  LoopifyVariantSelfAssign::lst cur_l = l;
  while (n != 0) {
    uint64_t m = n - 1;
    if (std::holds_alternative<LoopifyVariantSelfAssign::lst::Nil>(cur_l.v())) {
      return s;
    } else if (std::holds_alternative<LoopifyVariantSelfAssign::lst::One>(
                   cur_l.v())) {
      const auto &[k] = std::get<LoopifyVariantSelfAssign::lst::One>(cur_l.v());
      s = s + k;
      cur_l = lst::cons(k, lst::one(k + 1));
      n = m;
    } else {
      const auto &[x, t] =
          std::get<LoopifyVariantSelfAssign::lst::Cons>(cur_l.v());
      s = s + x;
      cur_l = LoopifyVariantSelfAssign::lst(*t);
      n = m;
    }
  }
  return s;
}

uint64_t LoopifyVariantSelfAssign::go(uint64_t n) {
  return drain(n, lst::one(UINT64_C(1)), 0);
}
