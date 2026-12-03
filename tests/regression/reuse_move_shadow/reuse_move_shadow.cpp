#include "reuse_move_shadow.h"

uint64_t ReuseMoveShadow::tree_sum(const ReuseMoveShadow::tree &t) {
  if (std::holds_alternative<ReuseMoveShadow::tree::Leaf>(t.v())) {
    return 0;
  }
  const auto &[v, l, r] = std::get<ReuseMoveShadow::tree::Node>(t.v());
  return v + tree_sum(*l) + tree_sum(*r);
}

ReuseMoveShadow::tree ReuseMoveShadow::dup_left(const ReuseMoveShadow::tree &t,
                                                bool b) {
  if (b) {
    if (std::holds_alternative<ReuseMoveShadow::tree::Leaf>(t.v())) {
      return tree::leaf();
    }
    const auto &[v, l, _] = std::get<ReuseMoveShadow::tree::Node>(t.v());
    return tree::node(v, crane::shared_child(l), crane::shared_child(l));
  } else {
    return t;
  }
}
