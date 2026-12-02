#include "deque_deep_tree_stackoverflow.h"

DequeDeepTreeStackoverflow::rose
DequeDeepTreeStackoverflow::deep_tree(uint64_t depth) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  while (depth != 0) {
    ++_pending;
    --depth;
  }
  DequeDeepTreeStackoverflow::rose _result = rose::rleaf(UINT64_C(42));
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
  if (std::holds_alternative<DequeDeepTreeStackoverflow::rose::RLeaf>(_sv.v())) {
    const auto &[x] =
        std::get<DequeDeepTreeStackoverflow::rose::RLeaf>(_sv.v());
    return x;
  } else {
    return 0;
  }
}
