#include "single_threaded_heap.h"

SingleThreadedHeap::tree
SingleThreadedHeap::insert(uint64_t k, const SingleThreadedHeap::tree &t) {
  if (crane::holds_alternative<SingleThreadedHeap::tree::Leaf>(t.v())) {
    return tree::node(tree::leaf(), k, tree::leaf());
  } else {
    const auto &[l, k_, r] = crane::get<SingleThreadedHeap::tree::Node>(t.v());
    return k < k_ ? tree::node(insert(k, *l), k_, *r)
                  : tree::node(*l, k_, insert(k, *r));
  }
}

uint64_t SingleThreadedHeap::size(const SingleThreadedHeap::tree &t) {
  if (crane::holds_alternative<SingleThreadedHeap::tree::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[l, _, r] = crane::get<SingleThreadedHeap::tree::Node>(t.v());
    return 1 + size(*l) + size(*r);
  }
}

uint64_t SingleThreadedHeap::adder(uint64_t n, uint64_t m) { return n + m; }

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  if (len == 0) {
    return List<uint64_t>::nil();
  }
  uint64_t len0 = len - 1;
  return List<uint64_t>::cons(start, seq(start + 1, len0));
}
