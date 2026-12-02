#include "nested_tree_pair_literal.h"

uint64_t NestedTreePairLiteral::size(const NestedTreePairLiteral::tree &t) {
  if (std::holds_alternative<NestedTreePairLiteral::tree::Lf>(t.v())) {
    return 1;
  } else {
    const auto &[u] = std::get<NestedTreePairLiteral::tree::Nd>(t.v());
    return 2 * size(*u);
  }
}
