#pragma once
/// @file
/// Under `Loopify`, a recursive action answering `unit` has `Ret tt` after its
/// recursive call. `p k ;; Ret tt` is `p k`, so the call is a tail call and the
/// action a loop. Expected: extracts under `CRANE_CHECK_IR`; `t` prints "xxx".

#include <cstdint>
#include <iostream>

struct LoopifyUnitActionThenRetControlIr {
  static void p(uint64_t n);
  static uint64_t t();
};
