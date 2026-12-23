#pragma once
/// @file
/// `Loopify`: a tail-recursive function answering `unit` whose parameter `b` is
/// read only by a match whose branches are both `tt`. Dropping the function's
/// trailing returns drops that match, and with it the last read of `b`; the
/// loop's store to `b` is then dropped too, so the parameter is written unnamed
/// and nothing assigns it. `t = 1`.

#include <cstdint>

struct Nat {
  static bool even(uint64_t n);
};

struct LoopifyUnitFunctionUnreadParameter {
  static void p(uint64_t n, bool b);
  static inline const uint64_t t = []() -> uint64_t { return 1; }();
};
