#include "double_invoke_move.h"

DoubleInvokeMove::tree
DoubleInvokeMove::wrap_with(const DoubleInvokeMove::tree &t, uint64_t v) {
  return tree::node(t, v, tree::leaf());
}

uint64_t DoubleInvokeMove::left_value(const DoubleInvokeMove::tree &t) {
  if (std::holds_alternative<DoubleInvokeMove::tree::Leaf>(t.v())) {
    return 0;
  }
  const auto &[l, _, _] = std::get<DoubleInvokeMove::tree::Node>(t.v());
  if (std::holds_alternative<DoubleInvokeMove::tree::Leaf>(l->v())) {
    return 0;
  }
  const auto &[_, lv, _] = std::get<DoubleInvokeMove::tree::Node>(l->v());
  return lv;
}
