#pragma once
/// @file
/// Found by Ephyra round 28. A variant of `self_comparison_werror`
/// (regression: <tt>Nat\.eqb n n</tt> and kin): <tt>Nat\.eq_dec x x</tt> in an
/// `if`, seen
/// under <tt>Mapping\.NatInt</tt> and <tt>Mapping\.NatIntBDE</tt>, the operands
/// a
/// parameter or a `let`-bound variable.
///
/// Expected: compiles with the suite's flags; `result = 1`.
///
/// Fixed: written `x == x` (the sumbool is the C++ bool of which side
/// holds), which clang's `-Wtautological-compare` rejects under `-Werror`.
/// The self-comparison fold knew only boolean comparisons by name; it now
/// also folds to `left` any constant whose type decides the equality of
/// its last two arguments, <tt>forall \.\., {x = y} + {_}</tt>, applied to one
/// value.

#include <cstdint>

/// Implementation of `NAxiomsSig` by `nat`
struct Nat {};

struct EqDecSelfWerror {
  static uint64_t f(uint64_t _x);
  static inline const uint64_t result = f(UINT64_C(4));
};
