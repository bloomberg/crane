#include "deep_map.h"

DeepMap::tree<uint64_t> DeepMap::build_right(uint64_t n,
                                             DeepMap::tree<uint64_t> acc) {
  // Tail recursion as a loop.
  DeepMap::tree<uint64_t> cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t n_ = n - 1;
    cur_acc =
        tree<uint64_t>::node(tree<uint64_t>::leaf(), n, std::move(cur_acc));
    n = n_;
  }
  return cur_acc;
}

DeepMap::tree<uint64_t> DeepMap::map_inc(const DeepMap::tree<uint64_t> &t) {
  return tmap<uint64_t, uint64_t>([](uint64_t x) { return x + 1; }, t);
}

uint64_t DeepMap::root_or_zero(const DeepMap::tree<uint64_t> &t) {
  if (std::holds_alternative<DeepMap::tree<uint64_t>::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[_, x, _] = std::get<DeepMap::tree<uint64_t>::Node>(t.v());
    return x;
  }
}
