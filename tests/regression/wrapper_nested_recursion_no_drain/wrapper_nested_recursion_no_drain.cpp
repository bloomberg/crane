#include "wrapper_nested_recursion_no_drain.h"

WrapperNestedRecursionNoDrain::rose
WrapperNestedRecursionNoDrain::deep(uint64_t n) {
  std::size_t _pending = 0;
  while (n != 0) {
    ++_pending;
    --n;
  }
  WrapperNestedRecursionNoDrain::rose _result = rose::rleaf(42);
  while (_pending != 0) {
    _result = rose::rnode(
        box<WrapperNestedRecursionNoDrain::rose>::box0(std::move(_result)));
    --_pending;
  }
  return _result;
}

uint64_t WrapperNestedRecursionNoDrain::test_deep(uint64_t n) {
  auto &&_sv = deep(n);
  if (std::holds_alternative<WrapperNestedRecursionNoDrain::rose::RNode>(
          _sv.v())) {
    return 0;
  } else {
    const auto &[x] =
        std::get<WrapperNestedRecursionNoDrain::rose::RLeaf>(_sv.v());
    return x;
  }
}
