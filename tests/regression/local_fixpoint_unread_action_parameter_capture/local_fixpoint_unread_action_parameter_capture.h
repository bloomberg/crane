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
  template <typename T1>
  static uint64_t p_crane_go(const uint64_t n,
                             const crane::fn<uint64_t(std::monostate)>,
                             const uint64_t a) {
    if (n == 0) {
      return a;
    }
    uint64_t k = n - 1;
    return p_crane_go<T1>(k, [=](std::monostate) { return k; }, a);
  }

  static uint64_t p(uint64_t a);
  static uint64_t t();
};
