#pragma once
/// @file
/// An erased-mode `itree` fixpoint that makes two self-calls in sequence
/// (`walk f l m;; walk f m r`, the shape of an in-place quicksort) under
/// Loopify: the first call is a discarded statement, no resume of the frame
/// machine, and the second is a tail call, so `walk` lowers to a loop the plan
/// commits to.

#include "saturating.h"
#include <cstdint>
#include <numeric>

struct ItreeTwoSelfCalls {
  /// Visits the midpoints of `l..r`, left half first; @p fuel bounds the depth.
  static void walk(uint64_t fuel, uint64_t l, uint64_t r);
  static void run(uint64_t n);
};

struct TickE {
  // DATA
  uint64_t n;

  // ACCESSORS
  TickE clone() const { return {n}; }

  // CREATORS
  static TickE tick(uint64_t n) { return {n}; }
};
