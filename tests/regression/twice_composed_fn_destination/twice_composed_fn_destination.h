#pragma once
/// @file
/// Found by Ephyra round 25. A polymorphic function instantiated at a function
/// type, `twice` at `A := nat -> nat`, whose step is a `let` of a two-argument
/// local function followed by a lambda that partially applies it,
/// <tt>let cf := fun y j =\> \.\.\. in fun c =\> cf (c 1)</tt>. The generated
/// C++ was right, but the typed-fit check found the partial application, a
/// closure `nat -> nat`, stored in a destination typed `nat`: an argument
/// written as a `let` got no slot type, so the lambda it ends in was typed at
/// the flat arity of `A -> A`.
///
/// Fixed: a `let` in argument position is the value its body is, and is written
/// against the parameter as that body would be (`Calls.argument_position`).

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct TwiceComposedFnDestination {
  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, A> &&
             std::is_invocable_r_v<A, F0 &, const A &>
  static A twice(F0 &&f, const A &x) {
    return f(f(x));
  }

  static uint64_t h(uint64_t k, uint64_t x);
  static inline const uint64_t result = h(2, 5);
};
