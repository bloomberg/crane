#pragma once
/// @file
/// A direct call in a function body gives the conditional expression the
/// callee's `nat` destination, while the enclosing function returns `bool`.

#include <cstdint>

struct DirectCallArgumentPlan {
  static bool is_small(uint64_t n);
  static bool select(bool b, uint64_t n);
};
