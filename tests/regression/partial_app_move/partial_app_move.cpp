#include "partial_app_move.h"

uint64_t PartialAppMove::sum_values(const PartialAppMove::tree &t, uint64_t x) {
  if (std::holds_alternative<PartialAppMove::tree::Leaf>(t.v())) {
    return x;
  }
  const auto &[l, v, r] = std::get<PartialAppMove::tree::Node>(t.v());
  if (std::holds_alternative<PartialAppMove::tree::Leaf>(l->v())) {
    return v + x;
  }
  const auto &[_, lv, _] = std::get<PartialAppMove::tree::Node>(l->v());
  if (std::holds_alternative<PartialAppMove::tree::Leaf>(r->v())) {
    return lv + x;
  }
  const auto &[_, rv, _] = std::get<PartialAppMove::tree::Node>(r->v());
  return lv + rv + v + x;
}

PartialAppMove::tree PartialAppMove::wrap(const PartialAppMove::tree &t) {
  return tree::node(t, 0, tree::leaf());
}

uint64_t PartialAppMove::trigger_bug(PartialAppMove::tree t) {
  crane::fn<uint64_t(uint64_t)> f =
      [=](uint64_t _x0) -> uint64_t { return sum_values(t, _x0); };
  PartialAppMove::tree w = wrap(t);
  if (std::holds_alternative<PartialAppMove::tree::Leaf>(w.v())) {
    return f(UINT64_C(0));
  }
  return f(UINT64_C(99));
}
