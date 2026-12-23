#pragma once
/// @file
/// A function passes an action parameter on, inside another suspended action:
/// `twice (twice m)`. Expected: extracts under `CRANE_CHECK_IR`; `t` prints
/// "xxxx".

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <type_traits>
#include <variant>

struct NestedSuspendedActionIr {
  template <typename F>
    requires std::is_invocable_r_v<void, F &>
  static void twice(F &&m) {
    m();
    m();
  }

  static void four(const crane::fn<std::monostate()> &m);
  static uint64_t t();
};
