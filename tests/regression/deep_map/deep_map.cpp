#include "deep_map.h"

/// Build a maximally-unbalanced tree (right spine = linked list).
/// Tail-recursive via accumulator, should be loopified.
DeepMap::tree<uint64_t> DeepMap::build_right(uint64_t n,
                                             DeepMap::tree<uint64_t> acc) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  DeepMap::tree<uint64_t> _loop_acc = std::move(acc);
  while (true) {
    if (n <= 0) {
      return _loop_acc;
    }
    uint64_t n_ = n - 1;
    _loop_acc =
        tree<uint64_t>::node(tree<uint64_t>::leaf(), n, std::move(_loop_acc));
    n = n_;
  }
}

DeepMap::tree<uint64_t> DeepMap::map_inc(const DeepMap::tree<uint64_t> &t) {
  return tmap<uint64_t, uint64_t>([](uint64_t x) { return x + 1; }, t);
}

/// Get root value.
uint64_t DeepMap::root_or_zero(const DeepMap::tree<uint64_t> &t) {
  if (std::holds_alternative<typename DeepMap::tree<uint64_t>::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[_, a1, _] =
        std::get<typename DeepMap::tree<uint64_t>::Node>(t.v());
    return a1;
  }
}
