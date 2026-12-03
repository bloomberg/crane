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

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P t_rect(F &&uint64_t_0, const t &t0) {
    const auto &[n] = t0;
    return uint64_t_0(n);
  }

  template <typename P, typename F>
  static P t_rec(F &&uint64_t_0, const t &t0) {
    return t_rect<P>(uint64_t_0, t0);
  }

  static uint64_t uint64_t_(uint64_t n);
  static inline const uint64_t go = uint64_t_(1) + 2;
};
