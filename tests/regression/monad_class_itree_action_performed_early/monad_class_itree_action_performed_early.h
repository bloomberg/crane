#pragma once
/// @file
/// A class of monads has an instance at `itree ioE`, and a function over any
/// monad is called at it. The action is passed suspended, and performed as
/// often as the function runs it: twice in `t`, never in `t_when`. Found by
/// cranefuzz round 59 (hand probe). Expected: `t` prints "tt" and answers 4,
/// `t_when` prints nothing and answers 3.

#include "fn.h"
#include "obj.h"
#include <concepts>
#include <cstdint>
#include <iostream>
#include <utility>
#include <variant>

template <typename I>
concept Mon = requires {
  typename I::template M<crane::obj>;
  {
    I::template mret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
  {
    I::template mbind<crane::obj, crane::obj>(
        std::declval<typename I::template M<crane::obj>>(),
        std::declval<crane::fn<typename I::template M<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
};

struct MonadClassItreeActionPerformedEarly {
  template <Mon MonI, typename A>
  static typename MonI::template M<A> mret(const A &x) {
    return MonI::template mret<A>(x);
  }

  template <Mon MonI, typename A, typename B, typename F>
  static typename MonI::template M<B> mbind(typename MonI::template M<A> x,
                                            F &&x0) {
    return MonI::template mbind<A, B>(std::move(x), x0);
  }

  struct mio {
    template <typename A0> using M = crane::fn<A0()>;

    template <typename A0> static crane::fn<A0()> mret(A0 x) {
      return [=, x = std::move(x)]() { return x; };
    }

    template <typename A0, typename A1>
    static crane::fn<A1()> mbind(crane::fn<A0()> m,
                                 crane::fn<crane::fn<A1()>(A0)> k) {
      return [=, k = std::move(k), m = std::move(m)]() {
        A0 eta_ = m();
        return k(eta_)();
      };
    }
  };

  static_assert(Mon<mio>);

  template <Mon MonI>
  static typename MonI::template M<uint64_t>
  prog(typename MonI::template M<uint64_t> tick) {
    return MonI::template mbind<uint64_t, uint64_t>(tick, [=](uint64_t x) {
      return MonI::template mbind<uint64_t, uint64_t>(tick, [=](uint64_t y) {
        return MonI::template mret<uint64_t>(x + y);
      });
    });
  }

  static uint64_t t();

  template <Mon MonI>
  static typename MonI::template M<std::monostate>
  whenm(bool b, typename MonI::template M<std::monostate> m) {
    if (b) {
      return m;
    }
    return MonI::template mret<std::monostate>(std::monostate{});
  }

  static uint64_t t_when();
};
