#pragma once
/// @file
/// Test let-in expressions.

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct LetIn {
  static constexpr uint64_t simple_let = 5;
  static constexpr uint64_t nested_let = 3;
  static inline const uint64_t let_with_add = []() {
    uint64_t x = 3;
    uint64_t y = 4;
    return x + y;
  }();
  static constexpr uint64_t shadowed_let = 3;
  static uint64_t let_in_fun(uint64_t n);
  static inline const uint64_t let_fun = []() {
    uint64_t x = 5;
    return x + 1;
  }();

  template <typename A, typename B> struct pair {
    // DATA
    A a0;
    B a1;

    // ACCESSORS
    pair<A, B> clone() const { return {a0, a1}; }

    // CREATORS
    static pair<A, B> pair0(A a0, B a1) {
      return {std::move(a0), std::move(a1)};
    }
  };

  template <typename A, typename B, typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const A &, const B &>
  static P pair_rect(F &&pair0, const pair<A, B> &p) {
    const auto &[a, b] = p;
    return pair0(a, b);
  }

  template <typename A, typename B, typename P, typename F>
  static P pair_rec(F &&pair0, const pair<A, B> &p) {
    return pair_rect<A, B, P>(pair0, p);
  }

  static inline const uint64_t let_destruct = []() {
    pair<uint64_t, uint64_t> p = pair<uint64_t, uint64_t>::pair0(3, 4);
    const auto &[x, _] = p;
    return std::move(x);
  }();
  static inline const uint64_t multi_let = []() {
    uint64_t a = 1;
    uint64_t b = 2;
    uint64_t c = 3;
    return a + (b + c);
  }();
  static inline const uint64_t test_simple = simple_let;
  static inline const uint64_t test_nested = nested_let;
  static inline const uint64_t test_add = let_with_add;
  static inline const uint64_t test_shadow = shadowed_let;
  static inline const uint64_t test_fun_call = let_in_fun(3);
  static inline const uint64_t test_let_fun = let_fun;
  static inline const uint64_t test_destruct = let_destruct;
  static inline const uint64_t test_multi = multi_let;
};
