#include "wrapper_nested_recursion_no_drain.h"

WrapperNestedRecursionNoDrain::rose
WrapperNestedRecursionNoDrain::deep(uint64_t n) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  while (n != 0) {
    ++_pending;
    --n;
  }
  WrapperNestedRecursionNoDrain::rose _result = rose::rleaf(UINT64_C(42));
  while (_pending != 0) {
    _result = rose::rnode(
        box<WrapperNestedRecursionNoDrain::rose>::box0(std::move(_result)));
    --_pending;
  }
  return _result;
}

uint64_t WrapperNestedRecursionNoDrain::test_deep(uint64_t n) {
  auto &&_sv = deep(n);
  if (std::holds_alternative<WrapperNestedRecursionNoDrain::rose::RLeaf>(
          _sv.v())) {
    const auto &[x] =
        std::get<WrapperNestedRecursionNoDrain::rose::RLeaf>(_sv.v());
    return x;
  } else {
    return 0;
  }
}
