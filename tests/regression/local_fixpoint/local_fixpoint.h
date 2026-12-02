#pragma once
/// @file

#include "fn.h"
#include <utility>
#include <variant>

struct Monadic {
  template <typename S, typename A> using State = crane::fn<std::pair<A, S>(S)>;

  template <typename S, typename A> static State<S, A> state_return(A x) {
    return [=, x = std::move(x)](const S &s) { return std::make_pair(x, s); };
  }

  template <typename S, typename A, typename B>
  static State<S, B>
  state_bind(std::type_identity_t<State<S, A>> ma,
             std::type_identity_t<crane::fn<State<S, B>(A)>> f) {
    return [=, f = std::move(f), ma = std::move(ma)](const S &s) {
      auto [a, s_] = ma(s);
      return crane::apply2(f, std::move(a), std::move(s_));
    };
  }

  static State<bool, std::monostate> foo_state();
  static inline const bool foo = []() {
    crane::fn<State<bool, std::monostate>(std::monostate)> foo_state_ =
        [](std::monostate) {
          return state_bind<bool, std::monostate, std::monostate>(
              foo_state(), [](std::monostate) {
                return state_return<bool, std::monostate>(std::monostate{});
              });
        };
    auto [_, a] = crane::apply2(foo_state_, std::monostate{}, true);
    return a;
  }();
};
