#include <loopify_flatten_pair_children.h>

#include <cassert>
#include <cstdint>
#include <utility>

namespace {

using Pairs = LoopifyFlattenPairChildren::Pairs;
using Plain = LoopifyFlattenPairChildren::Plain;

// Deeper than the default C++ stack holds one frame per level for.
constexpr uint64_t depth = 100000;

uint64_t length(const List<uint64_t> &l) {
  uint64_t n = 0;
  const List<uint64_t> *p = &l;
  while (auto *c = std::get_if<List<uint64_t>::Cons>(&p->v())) {
    ++n;
    p = c->l.get();
  }
  return n;
}

List<uint64_t> one(uint64_t x) {
  return List<uint64_t>::cons(x, List<uint64_t>::nil());
}

} // namespace

int main() {
  assert(Pairs::m == 4);
  assert(Plain::pm == 4);

  // Nested through the children: each node's one child is the tree so far,
  // its last an empty leaf, so that the result stays one element long.
  {
    Pairs::tree t = Pairs::tree::leaf(one(0));
    for (uint64_t i = 1; i <= depth; ++i) {
      t = Pairs::tree::node(
          List<std::pair<Pairs::tree, uint64_t>>::cons(
              std::make_pair(t, i),
              List<std::pair<Pairs::tree, uint64_t>>::nil()),
          Pairs::tree::leaf(List<uint64_t>::nil()));
    }
    assert(length(Pairs::flatten(t)) == 1);
  }
  {
    Plain::ptree t = Plain::ptree::pleaf(one(0));
    for (uint64_t i = 1; i <= depth; ++i) {
      t = Plain::ptree::pnode(
          List<Plain::ptree>::cons(t, List<Plain::ptree>::nil()),
          Plain::ptree::pleaf(List<uint64_t>::nil()));
    }
    assert(length(Plain::pflatten(t)) == 1);
  }

  // Nested through the last child.
  {
    Pairs::tree t = Pairs::tree::leaf(one(0));
    for (uint64_t i = 1; i <= depth; ++i) {
      t = Pairs::tree::node(List<std::pair<Pairs::tree, uint64_t>>::nil(), t);
    }
    assert(length(Pairs::flatten(t)) == 1);
  }
  {
    Plain::ptree t = Plain::ptree::pleaf(one(0));
    for (uint64_t i = 1; i <= depth; ++i) {
      t = Plain::ptree::pnode(List<Plain::ptree>::nil(), t);
    }
    assert(length(Plain::pflatten(t)) == 1);
  }
  return 0;
}
