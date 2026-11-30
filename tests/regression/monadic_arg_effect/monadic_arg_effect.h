#pragma once
/// @file
/// A monadic function, or a function value of monadic codomain, runs its
/// effect where it is called: its result passed to a pure operation that
/// ignores it, or two results read in one expression, still run it, once
/// each, in order.

#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <variant>

struct MonadicArgEffect {
  static int64_t tick(int64_t n);
  static int64_t bound(int64_t n);

  template <typename F0> static int64_t bound_hof(F0 &&f, int64_t n) {
    f(n);
    return n;
  }

  static int64_t ordered(int64_t n);

  template <typename F0> static int64_t ordered_hof(F0 &&f, int64_t n) {
    int64_t x = f(n);
    int64_t y = f(static_cast<int64_t>((static_cast<uint64_t>(n) + 1) &
                                       UINT64_C(9223372036854775807)));
    return static_cast<int64_t>(
        (static_cast<uint64_t>(y) - static_cast<uint64_t>(x)) &
        UINT64_C(9223372036854775807));
  }
};
