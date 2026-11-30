#include "loopify_mutual_inline_temp.h"

LoopifyMutualInlineTemp::lst
LoopifyMutualInlineTemp::build(uint64_t n, LoopifyMutualInlineTemp::lst acc) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  LoopifyMutualInlineTemp::lst _loop_acc = std::move(acc);
  while (true) {
    if (n <= 0) {
      return _loop_acc;
    }
    uint64_t m = n - 1;
    _loop_acc = lst::cons(n, std::move(_loop_acc));
    n = m;
  }
}

uint64_t LoopifyMutualInlineTemp::hd(const LoopifyMutualInlineTemp::lst &l) {
  if (std::holds_alternative<typename LoopifyMutualInlineTemp::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[a0, _] =
        std::get<typename LoopifyMutualInlineTemp::lst::Cons>(l.v());
    return a0;
  }
}

uint64_t LoopifyMutualInlineTemp::even_step(
    uint64_t n, const LoopifyMutualInlineTemp::lst &l,
    const LoopifyMutualInlineTemp::lst &keep, uint64_t s) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  LoopifyMutualInlineTemp::lst _loop_keep = keep;
  LoopifyMutualInlineTemp::lst _loop_l = l;
  while (true) {
    if (n <= 0) {
      return s + hd(_loop_keep);
    }
    uint64_t m = n - 1;
    if (std::holds_alternative<typename LoopifyMutualInlineTemp::lst::Nil>(
            _loop_l.v())) {
      return s;
    } else {
      const auto &[a0, a1] =
          std::get<typename LoopifyMutualInlineTemp::lst::Cons>(_loop_l.v());
      LoopifyMutualInlineTemp::lst l0 =
          lst::cons(a0, lst::cons(a0, lst::nil()));
      uint64_t s0 = s + a0;
      if (m <= 0) {
        return s0 + hd(*a1);
      }
      uint64_t m0 = m - 1;
      if (std::holds_alternative<typename LoopifyMutualInlineTemp::lst::Nil>(
              l0.v_mut())) {
        return s0;
      } else {
        auto &[a00, a10] =
            std::get<typename LoopifyMutualInlineTemp::lst::Cons>(l0.v_mut());
        s = s0 + hd(*a1);
        _loop_keep = LoopifyMutualInlineTemp::lst(*a10);
        _loop_l = lst::cons(a00 + 1, lst::nil());
        n = m0;
      }
    }
  }
}

uint64_t LoopifyMutualInlineTemp::odd_step(
    uint64_t n, const LoopifyMutualInlineTemp::lst &l,
    const LoopifyMutualInlineTemp::lst &keep, uint64_t s) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  LoopifyMutualInlineTemp::lst _loop_keep = keep;
  LoopifyMutualInlineTemp::lst _loop_l = l;
  while (true) {
    if (n <= 0) {
      return s + hd(_loop_keep);
    }
    uint64_t m = n - 1;
    if (std::holds_alternative<typename LoopifyMutualInlineTemp::lst::Nil>(
            _loop_l.v())) {
      return s;
    } else {
      const auto &[a0, a1] =
          std::get<typename LoopifyMutualInlineTemp::lst::Cons>(_loop_l.v());
      LoopifyMutualInlineTemp::lst l0 = lst::cons(a0 + 1, lst::nil());
      uint64_t s0 = s + hd(_loop_keep);
      if (m <= 0) {
        return s0 + hd(*a1);
      }
      uint64_t m0 = m - 1;
      if (std::holds_alternative<typename LoopifyMutualInlineTemp::lst::Nil>(
              l0.v_mut())) {
        return s0;
      } else {
        auto &[a00, a10] =
            std::get<typename LoopifyMutualInlineTemp::lst::Cons>(l0.v_mut());
        s = s0 + a00;
        _loop_keep = LoopifyMutualInlineTemp::lst(*a10);
        _loop_l = lst::cons(a00, lst::cons(a00, lst::nil()));
        n = m0;
      }
    }
  }
}

uint64_t LoopifyMutualInlineTemp::go(uint64_t n) {
  return even_step(n, build(UINT64_C(4), lst::nil()), lst::nil(), UINT64_C(0));
}
