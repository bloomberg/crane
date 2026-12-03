#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <variant>

/// A constructor's factory method is named by lowercasing the constructor. For
/// `A : nat -> a` that collides with the type name `a`, so it is renamed to
/// `a0` -- which is exactly the default name given to the constructor's first
/// field. The struct then declares `uint64_t a0` and `static a a0(uint64_t)`.
struct FactoryFieldNameClash {
  struct a {
    // DATA
    uint64_t a0_0;

    // ACCESSORS
    a clone() const { return {a0_0}; }

    // CREATORS
    static a a0(uint64_t a0_0) { return {a0_0}; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P a_rect(F &&f, const a &a0) {
    const auto &[n] = a0;
    return f(n);
  }

  template <typename P, typename F> static P a_rec(F &&f, const a &a0) {
    return a_rect<P>(f, a0);
  }

  static uint64_t get(const a &x);
  static inline const uint64_t test = get(a::a0(1));
};
