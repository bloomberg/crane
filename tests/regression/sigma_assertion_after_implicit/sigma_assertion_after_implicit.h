#pragma once
/// @file
/// A `sig` parameter's precondition was asserted of the C++ parameter at the
/// position the `sig` had among the Rocq parameters that carry values,
/// counting one that `Crane Extraction Implicit` removes.  After a removed
/// parameter every assertion moved one parameter on: `x`'s `n > 5` was
/// asserted of `y`, which its own type keeps below 3, so every call
/// aborted, and the last `sig`'s precondition was dropped.

#include <cassert>
#include <cstdint>

struct SigmaAssertionAfterImplicit {
  static uint64_t f(uint64_t x, uint64_t y);
  static inline const uint64_t test = f(UINT64_C(7), UINT64_C(1));
};
