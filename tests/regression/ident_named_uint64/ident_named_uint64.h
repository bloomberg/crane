#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <variant>

struct IdentNamedUint64 {
  struct t {
    // DATA
    uint64_t a0;

    // ACCESSORS
    t clone() const { return {a0}; }

    // CREATORS
    static t uint64_t_(uint64_t a0) { return {a0}; }
  };

  template <typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
  static P t_rect(F0 &&f, const t &t0) {
    const auto &[n] = t0;
    return f(n);
  }

  template <typename P, typename F0> static P t_rec(F0 &&f, const t &t0) {
    return t_rect<P>(f, t0);
  }

  static uint64_t uint64_t_(uint64_t n);
  static inline const uint64_t go = uint64_t_(1) + 2;
};
