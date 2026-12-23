#pragma once
/// @file
/// `Loopify` under `CRANE_CHECK_IR=1`: a recursive action calls itself in the
/// action of a `bind` that is itself a bind, `p k ;; Ret 1`, and again in tail
/// position. The inner bind runs in a lambda invoked in place, so its call is
/// no turn: the function is a tail loop on the tail call alone, and its
/// ControlIR agrees. `t` prints "zzzz" and answers 1.

#include <cstdint>
#include <iostream>

struct LoopifyBindDiscardedSelfCallControlIr {
  static uint64_t p(uint64_t n);
  static uint64_t t();
};
