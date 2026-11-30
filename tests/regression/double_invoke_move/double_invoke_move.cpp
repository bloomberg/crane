#include "double_invoke_move.h"

DoubleInvokeMove::tree
DoubleInvokeMove::wrap_with(const DoubleInvokeMove::tree &t, uint64_t v) {
  return tree::node(t, v, tree::leaf());
}

uint64_t DoubleInvokeMove::left_value(const DoubleInvokeMove::tree &t) {
  if (std::holds_alternative<typename DoubleInvokeMove::tree::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[a0, _, _] =
        std::get<typename DoubleInvokeMove::tree::Node>(t.v());
    auto &&_sv0 = *a0;
    if (std::holds_alternative<typename DoubleInvokeMove::tree::Leaf>(_sv0.v())) {
      return 0;
    } else {
      const auto &[_, a10, _] =
          std::get<typename DoubleInvokeMove::tree::Node>(_sv0.v());
      return a10;
    }
  }
}
