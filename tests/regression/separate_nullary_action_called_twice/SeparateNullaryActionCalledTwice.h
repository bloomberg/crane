#pragma once
/// @file
/// Under separate extraction, an action without parameters is a function of
/// none, and a use of it is one call, `p()`. Expected: `t` prints "x".

#include <cstdint>
#include <iostream>

namespace SeparateNullaryActionCalledTwice {
struct SeparateNullaryActionCalledTwice {
  static void p();
  static uint64_t t();
};
} // namespace SeparateNullaryActionCalledTwice
