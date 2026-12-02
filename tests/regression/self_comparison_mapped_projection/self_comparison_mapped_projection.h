#pragma once
/// @file
/// Ephyra round 41: a self-comparison of one pair component,
/// `Nat.eqb (fst p) (fst p)`. `fst` is an operation mapping, so the
/// self-comparison fold did not count `fst p` twice as one value, and the
/// comparison was written `p.first == p.first` (clang: self-comparison always
/// evaluates to true, -Wtautological-compare). Fixed: Core_util.same_value
/// counts a pure operation mapping applied to one value twice as one value.
/// Expected: `t = 16`, `u (3, 4) = 1`.

#include <cstdint>
#include <utility>

struct SelfComparisonMappedProjection {
  static constexpr uint64_t t = 16;
  static uint64_t u(std::pair<uint64_t, uint64_t> _x);
};
