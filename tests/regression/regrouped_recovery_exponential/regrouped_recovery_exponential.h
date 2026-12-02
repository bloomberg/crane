#pragma once
/// @file
/// Found by Ephyra round 29 (open item of the round-28 fix of
/// `id_any_cast_flat_fn`). A callable recovered from a box (`Datatypes.id`
/// applied to a two-argument function) is regrouped to a curried slot (`twice`
/// at `A := (nat -> nat) -> nat -> nat`). Fixed: the regrouping adapter
/// re-evaluated the whole recovered expression, argument of `id` included, on
/// every call, so the `let m := lvl d' in ...` that Rocq evaluates once per
/// level was evaluated each time `twice` applied its function and `lvl d` made
/// `2^d` calls instead of `d` (measured: `lvl 16` 0.16 s, `lvl 22` 7.4 s,
/// `lvl 40` did not finish). The regrouping now binds a value that is not a
/// name or a closure once, where it is regrouped, and the adapter holds it by
/// move. Expected and now: `lvl 40 = 2^40` immediately.

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct Datatypes {
  template <typename A> static A id(A x);
};

struct RegroupedRecoveryExponential {
  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, A> &&
             std::is_invocable_r_v<A, F0 &, const A &>
  static A twice(F0 &&f, const A &x) {
    return f(f(x));
  }

  static uint64_t lvl(uint64_t d);
};

template <typename A> A Datatypes::id(A x) { return x; }
