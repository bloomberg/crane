#pragma once
/// @file
/// Test currying and partial application

#include <cstdint>
#include <numeric>
#include <type_traits>
#include <utility>
#include <variant>

struct Currying {
  static uint64_t add3(uint64_t a, uint64_t b, uint64_t c);
  static uint64_t add3_partial1(uint64_t b, uint64_t c);
  static uint64_t add3_partial2(uint64_t c);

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

  template <typename A, typename B, typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const A &, const B &>
  static P pair_rect(F0 &&f, const pair<A, B> &p) {
    const auto &[a, b] = p;
    return f(a, b);
  }

  template <typename A, typename B, typename P, typename F0>
  static P pair_rec(F0 &&f, const pair<A, B> &p) {
    return pair_rect<A, B, P>(f, p);
  }

  template <typename A, typename B, typename C, typename F0>
    requires std::is_invocable_r_v<C, F0 &, pair<A, B>>
  static C curry(F0 &&f, const A &a, const B &b) {
    return f(pair<A, B>::pair0(a, b));
  }

  template <typename A, typename B, typename C, typename F0>
  static C uncurry(F0 &&f, const pair<A, B> &p) {
    return pair_rect<A, B, C>(f, p);
  }

  static uint64_t pair_add(const pair<uint64_t, uint64_t> &p);
  static uint64_t curried_add(uint64_t x, uint64_t x0);
  static uint64_t
  uncurried_add3(const pair<uint64_t, pair<uint64_t, uint64_t>> &p);

  template <typename A, typename B, typename C, typename F0>
    requires std::is_invocable_r_v<C, F0 &, const A &, const B &>
  static C flip(F0 &&f, const B &b, const A &a) {
    return f(a, b);
  }

  static uint64_t sub(uint64_t n, uint64_t m);
  static uint64_t flipped_sub(uint64_t x, uint64_t x0);
  static uint64_t add_base(uint64_t n, uint64_t m);
  static uint64_t add_ten(uint64_t n);
  static inline const uint64_t test_add3 = add3(1, 2, 3);
  static inline const uint64_t test_partial1 = add3_partial1(2, 3);
  static inline const uint64_t test_partial2 = add3_partial2(3);
  static inline const uint64_t test_curried = curried_add(3, 4);
  static inline const uint64_t test_flip = flipped_sub(3, 7);
  static inline const uint64_t test_add_ten = add_ten(5);
};
