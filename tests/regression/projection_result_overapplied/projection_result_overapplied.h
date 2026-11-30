#pragma once
/// @file
/// Crane bug: the function held in a pair, projected with `fst` or `snd` and
/// applied to two arguments, is called one argument at a time.  Under
/// <tt>Mapping\.Std</tt> the projection is the inline text
/// <tt>\%a0\.first</tt>, and the
/// arguments it is over-applied to are applied after it one by one --
/// <tt>fp\.first(2)(3)</tt> -- while the component is a flat
/// `crane::fn<uint64_t(uint64_t, uint64_t)>`: "no matching function for
/// call".  The same function in an `option`, applied after a match, is
/// called flat.

#include "fn.h"
#include <cstdint>
#include <utility>

/// Implementation of `NAxiomsSig` by `nat`
struct Nat {};

struct ProjectionResultOverapplied {
  static inline const std::pair<crane::fn<uint64_t(uint64_t, uint64_t)>,
                                uint64_t> fp = std::make_pair(
      crane::fn<uint64_t(uint64_t, uint64_t)>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; }),
      UINT64_C(0));
  static inline const uint64_t direct = fp.first(UINT64_C(2), UINT64_C(3));
  static uint64_t
  getf(const std::pair<crane::fn<uint64_t(uint64_t, uint64_t)>, uint64_t> &x0_,
       uint64_t x1_, uint64_t x2_);
  static inline const uint64_t through_definition =
      getf(fp, UINT64_C(2), UINT64_C(3));
  static uint64_t apply_snd(
      const std::pair<uint64_t, crane::fn<uint64_t(uint64_t, uint64_t)>> &p);
  static inline const uint64_t second = apply_snd(std::make_pair(
      UINT64_C(4),
      crane::fn<uint64_t(uint64_t, uint64_t)>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 * _x1; })));
};
