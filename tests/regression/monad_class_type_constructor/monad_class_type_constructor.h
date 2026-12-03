#pragma once
/// @file

#include "fn.h"
#include "obj.h"
#include <concepts>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>

/// A monad typeclass over a type constructor (\`Mon (M : Type -\> Type)\`),
/// with a carrier (\`Opt\`) that is itself a definition. Exercises the
/// higher-kinded class parameter together with an erased callback passed to
/// \`mbind\`.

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

struct MonadClassTypeConstructor {
  template <Mon MonI, typename A>
  static typename MonI::template M<A> mret(const A &x) {
    return MonI::template mret<A>(x);
  }

  template <Mon MonI, typename A, typename B, typename F>
  static typename MonI::template M<B> mbind(typename MonI::template M<A> x,
                                            F &&x0) {
    return MonI::template mbind<A, B>(std::move(x), x0);
  }

  template <typename A> using Opt = std::optional<A>;

  struct MOpt {
    template <typename A0> using M = std::optional<A0>;

    template <typename A0> static std::optional<A0> mret(A0 a) {
      return std::make_optional<A0>(std::move(a));
    }

    template <typename A0, typename A1>
    static std::optional<A1> mbind(std::optional<A0> m,
                                   crane::fn<std::optional<A1>(A0)> f) {
      if (m.has_value()) {
        const A0 &a = *m;
        return f(a);
      }
      return std::optional<A1>();
    }
  };

  static_assert(Mon<MOpt>);
  static inline const Opt<uint64_t> prog =
      MOpt::template mbind<uint64_t, uint64_t>(
          MOpt::template mret<uint64_t>(UINT64_C(20)),
          [](uint64_t a) { return MOpt::template mret<uint64_t>(a + 22); });
  static inline const uint64_t go = []() -> uint64_t {
    if (prog.has_value()) {
      const uint64_t &n = *prog;
      return n;
    } else {
      return 0;
    }
  }();
};
