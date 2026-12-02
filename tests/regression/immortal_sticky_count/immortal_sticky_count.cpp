#include "immortal_sticky_count.h"

ImmortalStickyCount::tree ImmortalStickyCount::full(uint64_t d) {
  if (d == 0) {
    return tree::leaf();
  }
  uint64_t k = d - 1;
  return tree::node(full(k), d, full(k));
}

uint64_t ImmortalStickyCount::size(const ImmortalStickyCount::tree &t) {
  if (crane::holds_alternative<ImmortalStickyCount::tree::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[l, _, r] = crane::get<ImmortalStickyCount::tree::Node>(t.v());
    return size(*l) + size(*r) + 1;
  }
}

ImmortalStickyCount::tree ImmortalStickyCount::fresh(uint64_t d) {
  return full(d);
}

uint64_t ImmortalStickyCount::sizes(uint64_t n, uint64_t acc) {
  if (n == 0) {
    return acc;
  }
  uint64_t k = n - 1;
  return sizes(k, acc + size(table));
}
