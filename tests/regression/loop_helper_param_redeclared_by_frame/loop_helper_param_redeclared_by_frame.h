#pragma once
/// @file
/// Ephyra round 40: a local helper `h`, called twice with the same variable `y`
/// for `acc`, whose non-tail recursion Loopify makes a frame machine.
/// Local_closures (R4) drops `acc`, which every call passes `y`, and renames it
/// `y` in the body; but the frame machine declares `acc` again, as a frame
/// field (`auto [acc, k] = ...`), so the field is named `y` and shadows the
/// outer `y` the base case reads (`Ret y` returned the field). Expected:
/// `t = 79` (44 + 35), as `vm_compute` gives; Crane gave 53.

#include "small_vector.h"
#include <cstdint>
#include <utility>
#include <variant>

struct LoopHelperParamRedeclaredByFrame {
  static uint64_t g(uint64_t y);
  static inline const uint64_t t = []() { return g(16); }();
};
