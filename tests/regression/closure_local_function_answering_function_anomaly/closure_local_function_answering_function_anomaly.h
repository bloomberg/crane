#pragma once
/// @file
/// A local function named by a `let`, annotated with an event family
/// (`itree ioE (nat -> nat)`), in a function argument and called twice: the
/// annotation fixes the family, read at its eta-expansion (`ioE _`) as every
/// declared type spells it, so the binding's type is closed and no type
/// parameter of the binding's own is left for the lifted helper to take `ioE`
/// at. `t` prints nothing and answers 9.

#include "fn.h"
#include <cstdint>

struct ClosureLocalFunctionAnsweringFunctionAnomaly {
  template <typename F> static uint64_t run(F &&f) {
    crane::fn<uint64_t(uint64_t)> g = f(UINT64_C(1));
    return g(UINT64_C(2));
  }

  static uint64_t t();
};
