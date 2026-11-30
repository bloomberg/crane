#include "reuse_move_shadow.h"

uint64_t ReuseMoveShadow::tree_sum(const ReuseMoveShadow::tree &t) {
  if (std::holds_alternative<typename ReuseMoveShadow::tree::Node>(t.v())) {
    const auto &[a0, a1, a2] =
        std::get<typename ReuseMoveShadow::tree::Node>(t.v());
    return a0 + tree_sum(*a1) + tree_sum(*a2);
  } else {
    return 0;
  }
}

ReuseMoveShadow::tree ReuseMoveShadow::dup_left(const ReuseMoveShadow::tree &t,
                                                bool b) {
  if (b) {
    if (std::holds_alternative<typename ReuseMoveShadow::tree::Node>(t.v())) {
      const auto &[a0, a1, _] =
          std::get<typename ReuseMoveShadow::tree::Node>(t.v());
      return tree::node(a0, crane::shared_child(a1), crane::shared_child(a1));
    } else {
      return tree::leaf();
    }
  } else {
    return t;
  }
}
