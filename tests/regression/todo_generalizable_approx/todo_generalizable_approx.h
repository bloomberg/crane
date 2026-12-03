#pragma once
/// @file

#include <cstdint>
#include <type_traits>

struct TodoGeneralizableApprox {
  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, uint64_t> &&
             std::is_invocable_r_v<uint64_t, F &, uint64_t &>
  static uint64_t apply_twice(F &&f, uint64_t x) {
    return f(f(x));
  }

  static uint64_t double_then_add(uint64_t x);
  static inline const uint64_t test1 =
      apply_twice([](uint64_t n) { return n + 1; }, 5);
  static inline const uint64_t test2 = double_then_add(3);
};
