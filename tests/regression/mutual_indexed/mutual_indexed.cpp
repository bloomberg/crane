#include "mutual_indexed.h"

uint64_t MutualIndexed::even_val(uint64_t, const MutualIndexed::EvenTree &t) {
  if (std::holds_alternative<MutualIndexed::EvenTree::ELeaf>(t.v())) {
    return 0;
  } else {
    const auto &[_, v, _] = std::get<MutualIndexed::EvenTree::ENode>(t.v());
    return v;
  }
}

uint64_t MutualIndexed::odd_val(uint64_t, const MutualIndexed::OddTree &t) {
  const auto &[_, v, _] = std::get<MutualIndexed::OddTree::ONode>(t.v());
  return v;
}
