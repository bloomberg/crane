#pragma once
/// @file
/// A function passes an action parameter on, inside another suspended action:
/// `twice (twice m)`. Expected: extracts under `CRANE_CHECK_IR`; `t` prints
/// "xxxx".

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <variant>

struct NestedSuspendedActionIr {
  template <typename F> static void twice(F &&m) {
    m(std::monostate{});
    m(std::monostate{});
  }

  static void four(const crane::fn<void(std::monostate)> &m);
  static uint64_t t();
};
