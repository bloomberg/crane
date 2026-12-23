#pragma once
/// @file
/// A class's method answering `unit` is called in a branch of a match whose
/// value is used: the method returns `void`, and the branch performs it and
/// answers `std::monostate{}`, as a call of a definition does. Found by
/// cranefuzz (FZ_EFFX, Loopify everywhere). Expected: `t true` prints "a",
/// `t false` prints "bbb"; both answer 1.

#include <concepts>
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

template <typename I>
concept logger = requires {
  { I::log(std::declval<std::string>()) } -> std::convertible_to<void>;
};

struct UnitMethodCallInBranch {
  struct l_out {
    static void log(std::string s) { std::cout << s; }
  };

  static_assert(logger<l_out>);

  template <typename F> static void when(bool c, F &&m) {
    if (c) {
      m();
    }
  }

  template <typename F> static void rep(uint64_t n, F &&m) {
    if (n == 0) {
      return;
    }
    uint64_t k = n - 1;
    m();
    rep(k, m);
  }

  static uint64_t t(bool c);
};
