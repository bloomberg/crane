#include "mem_safety_probe19.h"

uint64_t MemSafetyProbe19::option_fn(const MemSafetyProbe19::tree &t,
                                     const MemSafetyProbe19::myopt<uint64_t> &o,
                                     uint64_t n) {
  if (std::holds_alternative<typename MemSafetyProbe19::myopt<uint64_t>::Mynone>(
          o.v())) {
    return n;
  } else {
    const auto &[a0] =
        std::get<typename MemSafetyProbe19::myopt<uint64_t>::Mysome>(o.v());
    return t.tree_sum() + a0 + n;
  }
}

uint64_t MemSafetyProbe19::choice_fn(const MemSafetyProbe19::tree &t,
                                     MemSafetyProbe19::Choice c, uint64_t n) {
  switch (c) {
  case Choice::CLEFT: {
    return t.tree_sum() + n;
  }
  case Choice::CRIGHT: {
    return n;
  }
  case Choice::CBOTH: {
    return t.tree_sum() + t.tree_sum() + n;
  }
  default:
    std::unreachable();
  }
}

uint64_t MemSafetyProbe19::make_adder(uint64_t n, bool b, uint64_t x0_) {
  MemSafetyProbe19::tree t = tree::node(tree::leaf(), n, tree::leaf());
  if (b) {
    return t.tree_sum() + x0_;
  }
  return x0_;
}
