#pragma once
/// @file
/// A name bound to `Ret a` in an erased `itree` is another name for `a`, as one
/// bound by `let b := a` is, so a comparison of the two is decided rather than
/// written `a == a`, which `-Werror` refuses. Expected: `t = 1`.

#include <cstdint>

struct BindRetAliasSelfComparison {
  static uint64_t f(uint64_t _x);
  static uint64_t t();
};
