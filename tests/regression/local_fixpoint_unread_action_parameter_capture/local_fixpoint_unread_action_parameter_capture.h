#pragma once
/// @file
/// A local fixpoint applied where it is written, with a parameter that is an
/// action it never reads, is lifted to a function of the module; the enclosing
/// function's parameter `a`, which its body reads, becomes a trailing parameter
/// of the helper, and the call passes it. Found by cranefuzz round 58 (FZ_EFFX,
/// FZ_SEP). Expected: compiles; `t` prints nothing and answers 4.

#include "fn.h"
#include <cstdint>
#include <variant>

struct LocalFixpointUnreadActionParameterCapture {
  static uint64_t p(uint64_t a);
  static uint64_t t();
};
