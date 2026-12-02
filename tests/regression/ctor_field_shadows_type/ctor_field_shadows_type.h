#pragma once
/// @file
/// A constructor field takes its name from the Rocq binder. When that name is
/// also the name of a type in scope at the field's declaration — here the
/// enclosing inductive `t` itself — the member declaration hides the type, and
/// every later use of the bare type name in the same struct stops naming a
/// type. The field's name has to be renamed away from the types visible beside
/// it.

#include <cstdint>
#include <type_traits>
#include <variant>

struct CtorFieldShadowsType {
  struct t {
    // DATA
    uint64_t t_0;
    uint64_t extra;

    // ACCESSORS
    t clone() const { return {t_0, extra}; }

    // CREATORS
    static t mk(uint64_t t_0, uint64_t extra) { return {t_0, extra}; }
  };

  template <typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &, const uint64_t &>
  static P t_rect(F0 &&f, const t &t0) {
    const auto &[t1, extra] = t0;
    return f(t1, extra);
  }

  template <typename P, typename F0> static P t_rec(F0 &&f, const t &t0) {
    return t_rect<P>(f, t0);
  }

  static uint64_t total(const t &x);
  static inline const uint64_t answer = total(t::mk(UINT64_C(1), UINT64_C(2)));
};
