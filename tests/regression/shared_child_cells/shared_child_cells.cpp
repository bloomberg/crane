#include "shared_child_cells.h"

SharedChildCells::tree
SharedChildCells::insert(uint64_t x, const SharedChildCells::tree &t) {
  if (std::holds_alternative<SharedChildCells::tree::Leaf>(t.v())) {
    return tree::node(tree::leaf(), x, tree::leaf());
  } else {
    const auto &[l, k, r] = std::get<SharedChildCells::tree::Node>(t.v());
    if (x < k) {
      return tree::node(insert(x, *l), k, crane::shared_child(r));
    }
    if (k < x) {
      return tree::node(crane::shared_child(l), k, insert(x, *r));
    }
    return t;
  }
}

uint64_t SharedChildCells::sum(const SharedChildCells::tree &t) {
  if (std::holds_alternative<SharedChildCells::tree::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[l, k, r] = std::get<SharedChildCells::tree::Node>(t.v());
    return sum(*l) + k + sum(*r);
  }
}

SharedChildCells::tree
SharedChildCells::mirror_root(const SharedChildCells::tree &t) {
  if (std::holds_alternative<SharedChildCells::tree::Leaf>(t.v())) {
    return tree::leaf();
  } else {
    const auto &[l, k, r] = std::get<SharedChildCells::tree::Node>(t.v());
    return tree::node(crane::shared_child(r), k, crane::shared_child(l));
  }
}
