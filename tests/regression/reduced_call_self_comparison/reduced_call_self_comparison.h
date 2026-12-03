#pragma once
/// @file
/// A call of a fixpoint on a constructor in the parameter it matches,
/// `fold_left g [] a`, is reduced to `a`; the comparison around it,
/// `Nat.ltb a a`, was left as `a < a` (`-Wtautological-compare`). A comparison
/// of one value with itself a reduction leaves is folded. Ephyra round 42.
/// Expected: `t` is 2.

#include <cstdint>

struct ReducedCallSelfComparison {
  static uint64_t f(uint64_t a);
  static inline const uint64_t t = f(3);
};
