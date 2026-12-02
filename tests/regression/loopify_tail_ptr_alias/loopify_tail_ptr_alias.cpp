#include "loopify_tail_ptr_alias.h"

uint64_t LoopifyTailPtrAlias::hd(const LoopifyTailPtrAlias::lst &l) {
  if (std::holds_alternative<LoopifyTailPtrAlias::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[x, _] = std::get<LoopifyTailPtrAlias::lst::Cons>(l.v());
    return x;
  }
}

uint64_t LoopifyTailPtrAlias::rot(uint64_t n, const LoopifyTailPtrAlias::lst &l,
                                  const LoopifyTailPtrAlias::lst &acc,
                                  uint64_t s) {
  // Tail recursion as a loop.
  LoopifyTailPtrAlias::lst cur_acc = acc;
  LoopifyTailPtrAlias::lst cur_l = l;
  while (n != 0) {
    uint64_t m = n - 1;
    if (std::holds_alternative<LoopifyTailPtrAlias::lst::Nil>(cur_l.v())) {
      return s;
    } else {
      const auto &[x, t] = std::get<LoopifyTailPtrAlias::lst::Cons>(cur_l.v());
      if (x == 0) {
        LoopifyTailPtrAlias::lst _next_acc(*t);
        s = s + hd(cur_acc);
        cur_l = lst::cons(UINT64_C(0), lst::cons(m, lst::nil()));
        n = m;
        cur_acc = std::move(_next_acc);
      } else {
        return s;
      }
    }
  }
  return s;
}

uint64_t LoopifyTailPtrAlias::go(uint64_t n) {
  return rot(n, lst::cons(UINT64_C(0), lst::cons(UINT64_C(7), lst::nil())),
             lst::nil(), 0);
}
