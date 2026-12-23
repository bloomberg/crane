#pragma once
/// @file
/// A polymorphic function takes an action answering a function `A -> B` and
/// applies the answer in a second bind: the answer is bound at `A`, the
/// function's own template parameter. Expected: `t` prints "xy" and answers 3.

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <type_traits>

struct ActionAnsweringFunctionArgument {
  template <typename A, typename B, typename F, typename G>
    requires std::is_invocable_r_v<A, G &>
  static B ap(F &&f, G &&x) {
    crane::fn<B(A)> g = f();
    return g(x());
  }

  static uint64_t t();
};
