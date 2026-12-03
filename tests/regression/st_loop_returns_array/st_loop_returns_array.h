#pragma once
/// @file
/// A local loop helper in an ST action returning an array: its body was lowered
/// against the enclosing action's result (`nat`) on `main`, and, once a
/// sequential monad's result stopped looking erased, against the monad type
/// itself (typed-fit check: an `ST.array` put in a slot of type `itree`). The
/// helper's body returns the monad's result type. Ephyra round 43. Expected:
/// `t` is 3.

#include "obj.h"
#include <cstdint>
#include <memory>
#include <span>
#include <utility>
#include <valarray>

struct STLoopReturnsArray {
  static uint64_t v(const bool *_x0, uint64_t i);
  static inline const uint64_t t = []() {
    std::shared_ptr<bool> r0 = std::make_shared<bool>(true);
    return v(&*r0, 4);
  }();
};
