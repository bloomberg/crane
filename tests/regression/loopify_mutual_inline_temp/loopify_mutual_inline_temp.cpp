#include "loopify_mutual_inline_temp.h"

LoopifyMutualInlineTemp::lst
LoopifyMutualInlineTemp::build(uint64_t n, LoopifyMutualInlineTemp::lst acc) {
  // Tail recursion as a loop.
  LoopifyMutualInlineTemp::lst cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t m = n - 1;
    cur_acc = lst::cons(n, std::move(cur_acc));
    n = m;
  }
  return cur_acc;
}

uint64_t LoopifyMutualInlineTemp::hd(const LoopifyMutualInlineTemp::lst &l) {
  if (std::holds_alternative<LoopifyMutualInlineTemp::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[x, _] = std::get<LoopifyMutualInlineTemp::lst::Cons>(l.v());
    return x;
  }
}

uint64_t LoopifyMutualInlineTemp::even_step(
    uint64_t n, const LoopifyMutualInlineTemp::lst &l,
    const LoopifyMutualInlineTemp::lst &keep, uint64_t s) {
  // Tail recursion as a loop.
  LoopifyMutualInlineTemp::lst cur_keep = keep;
  LoopifyMutualInlineTemp::lst cur_l = l;
  while (n != 0) {
    uint64_t m = n - 1;
    if (std::holds_alternative<LoopifyMutualInlineTemp::lst::Nil>(cur_l.v())) {
      return s;
    } else {
      const auto &[x, t] =
          std::get<LoopifyMutualInlineTemp::lst::Cons>(cur_l.v());
      LoopifyMutualInlineTemp::lst l0 = lst::cons(x, lst::cons(x, lst::nil()));
      uint64_t s0 = s + x;
      if (m == 0) {
        return s0 + hd(*t);
      }
      uint64_t m0 = m - 1;
      if (std::holds_alternative<LoopifyMutualInlineTemp::lst::Nil>(l0.v_mut())) {
        return s0;
      } else {
        auto &[x0, t0] =
            std::get<LoopifyMutualInlineTemp::lst::Cons>(l0.v_mut());
        s = s0 + hd(*t);
        cur_keep = LoopifyMutualInlineTemp::lst(*t0);
        cur_l = lst::cons(x0 + 1, lst::nil());
        n = m0;
      }
    }
  }
  return s + hd(cur_keep);
}

uint64_t LoopifyMutualInlineTemp::odd_step(
    uint64_t n, const LoopifyMutualInlineTemp::lst &l,
    const LoopifyMutualInlineTemp::lst &keep, uint64_t s) {
  // Tail recursion as a loop.
  LoopifyMutualInlineTemp::lst cur_keep = keep;
  LoopifyMutualInlineTemp::lst cur_l = l;
  while (n != 0) {
    uint64_t m = n - 1;
    if (std::holds_alternative<LoopifyMutualInlineTemp::lst::Nil>(cur_l.v())) {
      return s;
    } else {
      const auto &[x, t] =
          std::get<LoopifyMutualInlineTemp::lst::Cons>(cur_l.v());
      LoopifyMutualInlineTemp::lst l0 = lst::cons(x + 1, lst::nil());
      uint64_t s0 = s + hd(cur_keep);
      if (m == 0) {
        return s0 + hd(*t);
      }
      uint64_t m0 = m - 1;
      if (std::holds_alternative<LoopifyMutualInlineTemp::lst::Nil>(l0.v_mut())) {
        return s0;
      } else {
        auto &[x0, t0] =
            std::get<LoopifyMutualInlineTemp::lst::Cons>(l0.v_mut());
        s = s0 + x0;
        cur_keep = LoopifyMutualInlineTemp::lst(*t0);
        cur_l = lst::cons(x0, lst::cons(x0, lst::nil()));
        n = m0;
      }
    }
  }
  return s + hd(cur_keep);
}

uint64_t LoopifyMutualInlineTemp::go(uint64_t n) {
  return even_step(n, build(4, lst::nil()), lst::nil(), 0);
}
