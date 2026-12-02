#include "fix_partial_app.h"

uint64_t FixPartialApp::count_nodes(const FixPartialApp::tree &t,
                                    uint64_t base) {
  if (std::holds_alternative<FixPartialApp::tree::Leaf>(t.v())) {
    return base;
  } else {
    const auto &[l, _, r] = std::get<FixPartialApp::tree::Node>(t.v());
    return count_nodes(*l, count_nodes(*r, base + 1));
  }
}

uint64_t FixPartialApp::tree_sum(const FixPartialApp::tree &t) {
  if (std::holds_alternative<FixPartialApp::tree::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[l, v, r] = std::get<FixPartialApp::tree::Node>(t.v());
    return tree_sum(*l) + v + tree_sum(*r);
  }
}
