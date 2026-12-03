#include "deque_deep_tree_stackoverflow.h"

DequeDeepTreeStackoverflow::rose
DequeDeepTreeStackoverflow::deep_tree(uint64_t depth) {
  std::size_t _pending = 0;
  while (depth != 0) {
    ++_pending;
    --depth;
  }
  DequeDeepTreeStackoverflow::rose _result = rose::rleaf(42);
  while (_pending != 0) {
    _result = rose::rnode([](auto _a0, auto _a1) {
      _a1.push_front(_a0);
      return _a1;
    }(std::move(_result), std::deque<DequeDeepTreeStackoverflow::rose>{}));
    --_pending;
  }
  return _result;
}

uint64_t DequeDeepTreeStackoverflow::test_deep(uint64_t n) {
  auto &&_sv = deep_tree(n);
  if (std::holds_alternative<DequeDeepTreeStackoverflow::rose::RNode>(_sv.v())) {
    return 0;
  } else {
    const auto &[x] =
        std::get<DequeDeepTreeStackoverflow::rose::RLeaf>(_sv.v());
    return x;
  }
}
