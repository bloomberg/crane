#pragma once
/// @file
/// `Loopify` under `CRANE_CHECK_IR=1`: a function answering `unit` calls itself
/// twice, the second time in tail position. The first call's value, of unit
/// type, is run as a discarded statement, where no machine resumes: it stays an
/// ordinary recursive call, and the function is a tail loop on the second call.
/// The discarded call is generated without a `return` after it. `t = 1`.

#include <cstdint>

struct LoopifyUnitTwoSelfCallsControlIr {
  static void p(uint64_t n);
  static inline const uint64_t t = []() -> uint64_t { return 1; }();
};
