#pragma once
/// @file

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

/// A parameterised inductive with a function field
/// (\`endo A := E : (A -\> A) -\> endo A\`) instantiated at a function type:
/// the argument's nested binders must stay curried to match the field's
/// \`std::function\<F(F)\>\` type.
struct ParamInductiveFnInstantiation {
  template <typename A> struct endo {
    // DATA
    crane::fn<A(A)> a0;

    // ACCESSORS
    endo<A> clone() const { return {a0}; }

    // CREATORS
    static endo<A> e(crane::fn<A(A)> a0) { return {std::move(a0)}; }
  };

  template <typename A, typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const crane::fn<A(A)> &>
  static P endo_rect(F0 &&f, const endo<A> &e) {
    const auto &[a] = e;
    return f(a);
  }

  template <typename A, typename P, typename F0>
  static P endo_rec(F0 &&f, const endo<A> &e) {
    return endo_rect<A, P>(f, e);
  }

  template <typename A> static A run(const endo<A> &e, const A &x) {
    const auto &[f] = e;
    return f(x);
  }

  static inline const endo<crane::fn<uint64_t(uint64_t)>> d = []() {
    return endo<crane::fn<uint64_t(uint64_t)>>::e(
        [](crane::fn<uint64_t(uint64_t)> g) {
          return [=, g = std::move(g)](uint64_t n) { return g(g(n)); };
        });
  }();
  static inline const uint64_t go = run<crane::fn<uint64_t(uint64_t)>>(
      d, [](uint64_t n) { return n + 1; })(UINT64_C(0));
};
