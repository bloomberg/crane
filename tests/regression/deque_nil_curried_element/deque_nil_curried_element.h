#pragma once
/// @file
/// Found by Ephyra round 28. Under `Mapping.DequeList`, a list literal (here
/// `nil`; a non-empty literal of lambdas failed the same way) whose element
/// type is a function transformer, `(nat -> nat) -> nat -> nat`, passed to a
/// polymorphic function (`hd_or`) whose result is the step of `twice`. The
/// template argument was spelled curried,
/// `hd_or<crane::fn<crane::fn<uint64_t(uint64_t)>(crane::fn<...>)>>`, but the
/// mapped list's element type flat,
/// `std::deque<crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>>`,
/// so deduction failed ("no matching function for call to 'hd_or'"); the
/// typed-fit check reported it (argument, unrelated).
///
/// Fixed: an argument the parameter states nothing more of is built at the
/// parameter at the call's grouping (`Calls.argument_position`); a custom
/// constructor takes a function type its destination groups otherwise at the
/// destination's grouping, in its type arguments, its fields and the closure it
/// names (`Construction.gen_expr_custom_cons`, `Constructors.custom`,
/// `Constructors.custom_field`), and a nullary one is typed at the
/// instantiation it was built at.

#include "fn.h"
#include <cstdint>
#include <deque>
#include <type_traits>
#include <utility>

struct DequeNilCurriedElement {
  template <typename A> static A hd_or(A d, const std::deque<A> &l) {
    if (l.empty()) {
      return d;
    } else {
      const A &x = l.front();
      std::deque<A> _x = std::deque<A>(l.begin() + 1, l.end());
      return x;
    }
  }

  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, A> &&
             std::is_invocable_r_v<A, F0 &, const A &>
  static A twice(F0 &&f, const A &x) {
    return f(f(x));
  }

  static inline const uint64_t result = []() {
    return twice<crane::fn<uint64_t(uint64_t)>>(
        hd_or<crane::fn<
            crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>(
            [](crane::fn<uint64_t(uint64_t)> g) {
              return [=, g = std::move(g)](uint64_t n) { return g(n) + 7; };
            },
            std::deque<crane::fn<
                crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>{}),
        [](uint64_t n) { return n * 2; })(UINT64_C(3));
  }();
};
