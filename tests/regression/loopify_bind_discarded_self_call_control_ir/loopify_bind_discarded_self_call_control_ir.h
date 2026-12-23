#pragma once
/// @file
/// `Loopify` under `CRANE_CHECK_IR=1`: a recursive action calls itself in the
/// action of a `bind` that is itself a bind, `p k ;; Ret 1`, and again in tail
/// position. The inner bind runs in a lambda invoked in place, so its call is
/// no turn of the machine: the machine is entered by the tail call only, and
/// its ControlIR agrees. `t` prints "zzzz" and answers 1.

#include "small_vector.h"
#include <cstdint>
#include <iostream>
#include <utility>
#include <variant>

struct LoopifyBindDiscardedSelfCallControlIr {
  static uint64_t p(uint64_t n);
  static uint64_t t();
};
