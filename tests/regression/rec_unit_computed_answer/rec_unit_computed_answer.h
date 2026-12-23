#pragma once
/// @file
/// In a `rec` answering `unit` one branch is `Ret tt`, and another answers a
/// computed `unit`. Found by cranefuzz round 59 (FZ_EFFX). Expected: `t` prints
/// nothing and answers 3.

#include <crane_fn.h>
#include <cstdint>
#include <variant>

struct RecUnitComputedAnswer {
  static void f(bool x, uint64_t n);
  static uint64_t t();
};
