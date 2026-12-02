#pragma once
/// @file
/// Found by Ephyra round 25. A polymorphic function instantiated at a function
/// type, `pick` at `A := (nat -> nat) -> nat -> nat`, fully applied and passed
/// as the step of another polymorphic function (`twice`). Crane eta-expanded
/// the call to the two arrows the instantiation adds past `pick`'s own and
/// applied the `crane::fn` that `pick` returns to both at once,
/// `pick<...>(true, f, g)(_x0, _x1)`, while the type argument the call writes
/// (the slot's grouping, `(nat -> nat) -> (nat -> nat)`) makes the result take
/// one argument at a time ("no matching function for call to object of type
/// 'crane::fn\<...\>'").
///
/// Fixed: a call that fills its callee's declared parameters is written as the
/// call whatever number of arrows the instantiation leaves after it
/// (`Application.eta_fun`'s `saturated`, which was limited to one); its result
/// is the callable the type argument spells, evaluated once, as Rocq evaluates
/// it.

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct PickCurriedFnOverapply {
  template <typename A> static A pick(bool b, A x, A y) {
    if (b) {
      return x;
    }
    return y;
  }

  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, A> &&
             std::is_invocable_r_v<A, F0 &, const A &>
  static A twice(F0 &&f, const A &x) {
    return f(f(x));
  }

  static inline const uint64_t result = []() {
    return twice<crane::fn<uint64_t(uint64_t)>>(
        pick<crane::fn<
            crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>(
            true,
            [](crane::fn<uint64_t(uint64_t)> g) {
              return [=, g = std::move(g)](uint64_t n) { return g(n + 1); };
            },
            [](crane::fn<uint64_t(uint64_t)> g) { return g; }),
        [](uint64_t n) { return n * 10; })(UINT64_C(1));
  }();
};
