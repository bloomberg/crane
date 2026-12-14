#pragma once
/// @file
/// Regression (found by qedb's verified SQL parser): `@id T f` where `f`
/// destructures a pair with `let '(a, b) := i in` and returns a partial
/// application (`plain (a + b)`, a function). The lambda is eta-expanded to the
/// arity of `T`, and the binders it gains were pushed into the match's one
/// branch by the spine, which extended the planned call of `plain` in place;
/// emission then met a call of two arguments where Core planned one, an anomaly
/// about static projections. The eta-expansion now applies the branch itself,
/// so the extended call is a new use. `test` is 7.

#include "fn.h"
#include <cstdint>
#include <utility>

struct Datatypes {
  template <typename A> static A id(A x);
};

struct IdLetPairPartialStaticProj {
  static uint64_t plain(uint64_t o, uint64_t _x);
  static uint64_t act(std::pair<uint64_t, uint64_t> a, uint64_t x);
  static inline const uint64_t test =
      act(std::make_pair(UINT64_C(1), UINT64_C(6)), 0);
};

template <typename A> A Datatypes::id(A x) { return x; }
