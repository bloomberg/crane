#pragma once
/// @file
/// Found by Ephyra round 28. Under <tt>Mapping\.DequeList</tt>, a list literal
/// (here `nil`; a non-empty literal of lambdas failed the same way) whose
/// element type is a function transformer, `(nat -> nat) -> nat -> nat`,
/// passed to a polymorphic function (`hd_or`) whose result is the step of
/// `twice`. The template argument was spelled curried,
/// <tt>hd_or\<crane::fn\<crane::fn\<uint64_t(uint64_t)\>(crane::fn\<\.\.\.\>)\>\></tt>,
/// but
/// the mapped list's element type flat,
/// `std::deque<crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>>`,
/// so deduction failed ("no matching function for call to
/// 'hd_or'"); the typed-fit check reported it (argument, unrelated).
///
/// Fixed: an argument the parameter states nothing more of is built at the
/// parameter at the call's grouping (<tt>Calls\.argument_position</tt>); a
/// custom
/// constructor takes a function type its destination groups otherwise at
/// the destination's grouping, in its type arguments, its fields and the
/// closure it names (<tt>Construction\.gen_expr_custom_cons</tt>,
/// <tt>Constructors\.custom</tt>, <tt>Constructors\.custom_field</tt>), and a
/// nullary one
/// is typed at the instantiation it was built at.

#include "fn.h"
#include <cstdint>
#include <deque>
#include <type_traits>
#include <utility>

struct DequeNilCurriedElement {
  template <typename T1> static T1 hd_or(T1 d, const std::deque<T1> &l) {
    if (l.empty()) {
      return d;
    } else {
      const T1 &x = l.front();
      std::deque<T1> _x = std::deque<T1>(l.begin() + 1, l.end());
      return x;
    }
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1> &&
             std::is_invocable_r_v<T1, F0 &, const T1 &>
  static T1 twice(F0 &&f, const T1 &x) {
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
