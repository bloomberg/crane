#pragma once
/// @file
/// Test lambda expressions (anonymous functions)

#include <cstdint>
#include <type_traits>

struct Lambda {
  static uint64_t simple_lambda(uint64_t x);
  static uint64_t multi_arg(uint64_t n, uint64_t m);
  static uint64_t nested_lambda(uint64_t x, uint64_t y, uint64_t z);
  static uint64_t make_adder(uint64_t n, uint64_t m);
  static inline const uint64_t with_let = []() {
    uint64_t x = 5;
    return x * 2;
  }();

  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t &>
  static uint64_t apply_fn(F0 &&f, uint64_t x) {
    return f(x);
  }

  static inline const uint64_t use_apply =
      apply_fn([](uint64_t x) { return x + 1; }, 5);
  static inline const uint64_t test_simple = simple_lambda(5);
  static inline const uint64_t test_multi = multi_arg(3, 4);
  static inline const uint64_t test_nested = nested_lambda(1, 2, 3);
  static inline const uint64_t test_adder = make_adder(3, 5);
  static inline const uint64_t test_let = with_let;
  static inline const uint64_t test_apply = use_apply;
};
