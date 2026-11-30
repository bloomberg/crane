#pragma once
/// @file
/// Found by Ephyra round 28. Variant of round 25's
/// `twice_fn_transformer_step`: the same nested `twice` whose step
/// transforms function transformers, but over a two-argument function,
/// `A := (bool -> nat -> nat) -> bool -> nat -> nat`. The inner `twice`'s
/// template argument spelled the transformer over the flat
/// `crane::fn<uint64_t(bool, uint64_t)>`, and lowering bound the step's
/// first parameter `k` at it, but the representation plan, which planned
/// the lambda's binders against the Core instantiation, gave `k` the flat
/// three-argument type: `k h b n` was called `k(h, b, n)` ("no matching
/// function for call to object of type ..."; under CRANE_CHECK_IR,
/// "variable read binder type").
///
/// Fixed: the representation plan plans a lambda passed to a global at its
/// parameter at the call's grouping (<tt>Calls\.grouped_instantiation</tt>),
/// the
/// position of a call nested in another's argument being that argument's
/// parameter at the outer call's grouping
/// (<tt>Representation_plan\.region</tt>),
/// as lowering builds it.

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct TwiceTransformerTwoArg {
  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1> &&
             std::is_invocable_r_v<T1, F0 &, const T1 &>
  static T1 twice(F0 &&f, const T1 &x) {
    return f(f(x));
  }

  static inline const uint64_t result = []() {
    return twice<crane::fn<uint64_t(bool, uint64_t)>>(
        twice<crane::fn<crane::fn<uint64_t(bool, uint64_t)>(
            crane::fn<uint64_t(bool, uint64_t)>)>>(
            [](crane::fn<crane::fn<uint64_t(bool, uint64_t)>(
                crane::fn<uint64_t(bool, uint64_t)>)> k) {
              return [=, k = std::move(k)](
                  crane::fn<uint64_t(bool, uint64_t)> h) {
                return [=, k = k, h = std::move(h)](bool b,
                                                    uint64_t n) {
                  return k(h)(b, n) + 1;
                };
              };
            },
            [](crane::fn<uint64_t(bool, uint64_t)> h) {
              return [=, h = std::move(h)](bool b,
                                           uint64_t n) { return h(b, n) * 2; };
            }),
        [](bool, uint64_t n) { return n; })(true, UINT64_C(4));
  }();
};
