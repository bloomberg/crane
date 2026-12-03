#pragma once
/// @file
/// A conjunction of two tests of one value for equality with different
/// literals, `andb (N.eqb c 2147483648) (N.eqb 20 c)`, written
/// `c == 2147483648u && 20u == c` (-Wtautological-overlap-compare).
/// Pre-existing on main. Ephyra round 43 (FZ_LITERALS).
///
/// Fixed: `Core_util.fold_self_comparison` folds such a conjunction to `false`,
/// and the fold of spines reduces the conditional it leaves. Expected: `t` is
/// 3.

#include <cstdint>

struct ContradictoryEqualitiesConjunction {
  static uint64_t f(unsigned int c, uint64_t x);
  static inline const uint64_t t = f(20, 3);
};
