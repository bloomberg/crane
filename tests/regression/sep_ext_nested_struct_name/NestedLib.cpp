#include "NestedLib.h"

namespace NestedLib {
uint64_t Sub::size(const Sub::Tree &t) {
  if (std::holds_alternative<Sub::Tree::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[l, _, r] = std::get<Sub::Tree::Node>(t.v());
    return size(*l) + size(*r) + 1;
  }
}
} // namespace NestedLib
