#pragma once
/// @file
/// A remainder by zero is folded to its dividend, `N.modulo n 0` to `n`, which
/// can leave a comparison of one value with itself, `N.leb n (N.modulo n 0)`:
/// written `n <= n` (`-Wtautological-compare`). Ephyra round 42 (FZ_LITERALS,
/// under BDE).
///
/// Fixed: the fold of a spine folds a comparison of one value with itself too
/// (`Numeral_literal.fold`). Expected: `t` is 4.

#include <cstdint>

struct SelfComparisonFoldedDivision {
  static constexpr unsigned int c = 2;
  static unsigned int f(unsigned int n);
  static uint64_t g(uint64_t n);
  static inline const uint64_t t = static_cast<uint64_t>(f(c)) + g(4);
};
