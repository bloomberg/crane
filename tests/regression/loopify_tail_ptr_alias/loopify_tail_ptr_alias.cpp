#include "loopify_tail_ptr_alias.h"

uint64_t LoopifyTailPtrAlias::hd(const LoopifyTailPtrAlias::lst &l) {
  if (std::holds_alternative<typename LoopifyTailPtrAlias::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[a0, _] =
        std::get<typename LoopifyTailPtrAlias::lst::Cons>(l.v());
    return a0;
  }
}

uint64_t LoopifyTailPtrAlias::rot(uint64_t n, const LoopifyTailPtrAlias::lst &l,
                                  const LoopifyTailPtrAlias::lst &acc,
                                  uint64_t s) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  LoopifyTailPtrAlias::lst _loop_acc = acc;
  LoopifyTailPtrAlias::lst _loop_l = l;
  while (true) {
    if (n <= 0) {
      return s;
    }
    uint64_t m = n - 1;
    if (std::holds_alternative<typename LoopifyTailPtrAlias::lst::Nil>(
            _loop_l.v())) {
      return s;
    } else {
      const auto &[a0, a1] =
          std::get<typename LoopifyTailPtrAlias::lst::Cons>(_loop_l.v());
      if (a0 <= 0) {
        LoopifyTailPtrAlias::lst _next_acc(*a1);
        s = s + hd(_loop_acc);
        _loop_l = lst::cons(UINT64_C(0), lst::cons(m, lst::nil()));
        n = m;
        _loop_acc = std::move(_next_acc);
      } else {
        return s;
      }
    }
  }
}

uint64_t LoopifyTailPtrAlias::go(uint64_t n) {
  return rot(n, lst::cons(UINT64_C(0), lst::cons(UINT64_C(7), lst::nil())),
             lst::nil(), UINT64_C(0));
}
