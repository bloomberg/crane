#pragma once
/// @file
/// Found by Ephyra round 25. A polymorphic function instantiated at a
/// function type, `twice` at `A := nat -> nat`, whose step is a `let` of a
/// two-argument local function followed by a lambda that partially applies
/// it, <tt>let cf := fun y j =\> \.\.\. in fun c =\> cf (c 1)</tt>. The
/// generated C++ was
/// right, but the typed-fit check found the partial application, a closure
/// `nat -> nat`, stored in a destination typed `nat`: an argument written
/// as a `let` got no slot type, so the lambda it ends in was typed at the
/// flat arity of `A -> A`.
///
/// Fixed: a `let` in argument position is the value its body is, and is
/// written against the parameter as that body would be
/// (<tt>Calls\.argument_position</tt>).

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct TwiceComposedFnDestination {
  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1> &&
             std::is_invocable_r_v<T1, F0 &, const T1 &>
  static T1 twice(F0 &&f, const T1 &x) {
    return f(f(x));
  }

  static uint64_t h(uint64_t k, uint64_t x0_);
  static inline const uint64_t result = h(UINT64_C(2), UINT64_C(5));
};
