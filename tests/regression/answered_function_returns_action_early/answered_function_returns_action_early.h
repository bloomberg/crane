#pragma once
/// @file
/// A polymorphic function answers a function `nat -> A`, and is used at
/// `A := itree ioE unit`. Calling the answered function gives an action, held
/// suspended and performed once for each time it is run, not when it is built.
/// Found by cranefuzz round 59 (hand probe). Expected: `t` prints "qq" and
/// answers 1.

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <variant>

struct AnsweredFunctionReturnsActionEarly {
  template <typename A>
  static crane::fn<A(uint64_t)> gen(const A &d, uint64_t) {
    return [=, d = d](uint64_t) { return d; };
  }

  static uint64_t t();
};
