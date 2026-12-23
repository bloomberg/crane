#pragma once
/// @file
/// A type constructor that answers a function type, `rd X := nat -> X`, given
/// where a function takes any constructor: the call records it as itself, so
/// what the call returns, `H X` at `H := rd`, is the function type it is, and
/// can be applied. Expected: extracts under `CRANE_CHECK_IR`; `t1 = 14`,
/// `t2 = 1`, `t3 = 68`, `t4 = 6`, `t5 = 113`, `t6 = 21`.

#include "fn.h"
#include "obj.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct FunctionTypeFamilyArgument {
  template <typename F, typename G, typename H, typename X, typename I,
            typename J>
  static crane::rebind_t<H, X> compose(I &&a, J &&b, crane::rebind_t<F, X> x) {
    return b(std::type_identity<X>{}, a(std::type_identity<X>{}, std::move(x)));
  }

  template <typename F, typename G, typename X, typename H>
  static crane::rebind_t<G, X> one(H &&a, crane::rebind_t<F, X> x) {
    return a(std::type_identity<X>{}, std::move(x));
  }

  /// The element is what the function answers.
  template <typename A> using rd = crane::fn<A(uint64_t)>;

  template <typename X> static rd<X> later(std::type_identity_t<rd<X>> r) {
    return [=, r = std::move(r)](uint64_t s) { return r(s + 2); };
  }

  static inline const uint64_t t1 =
      compose<rd<crane::obj>, rd<crane::obj>, rd<crane::obj>, uint64_t>(
          []<typename X>(std::type_identity<X>,
                         std::type_identity_t<rd<X>> x) -> rd<X> {
            return later<X>(std::move(x));
          },
          []<typename X>(std::type_identity<X>,
                         std::type_identity_t<rd<X>> x) -> rd<X> {
            return later<X>(std::move(x));
          },
          [](uint64_t s) { return s + 8; })(UINT64_C(2));
  static inline const uint64_t t2 = []() -> uint64_t {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto compose_1 = crane::immortal(
        compose<rd<crane::obj>, rd<crane::obj>, rd<crane::obj>, bool>(
            []<typename X>(std::type_identity<X>,
                           std::type_identity_t<rd<X>> x) -> rd<X> {
              return later<X>(std::move(x));
            },
            []<typename X>(std::type_identity<X>,
                           std::type_identity_t<rd<X>> x) -> rd<X> {
              return later<X>(std::move(x));
            },
            [](uint64_t s) { return s == 6; }));
    if (compose_1(UINT64_C(2))) {
      return 1;
    } else {
      return 0;
    }
  }();
  /// The element is part of it.
  template <typename A> using st = crane::fn<std::pair<A, uint64_t>(uint64_t)>;

  template <typename X> static st<X> tick(std::type_identity_t<st<X>> m) {
    return [=, m = std::move(m)](uint64_t s) {
      auto [a, s_] = m(s);
      return std::make_pair(std::move(a), s_ + 1);
    };
  }

  static inline const st<uint64_t> get =
      [](uint64_t s) { return std::make_pair(s, s); };
  static inline const uint64_t t3 = []() -> uint64_t {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto compose_1 = crane::immortal(
        compose<st<crane::obj>, st<crane::obj>, st<crane::obj>, uint64_t>(
            []<typename X>(std::type_identity<X>,
                           std::type_identity_t<st<X>> x) -> st<X> {
              return tick<X>(std::move(x));
            },
            []<typename X>(std::type_identity<X>,
                           std::type_identity_t<st<X>> x) -> st<X> {
              return tick<X>(std::move(x));
            },
            get));
    auto [a, s] = compose_1(UINT64_C(6));
    return a * 10 + s;
  }();
  static inline const uint64_t t4 =
      one<st<crane::obj>, st<crane::obj>, uint64_t>(
          []<typename X>(std::type_identity<X>,
                         std::type_identity_t<st<X>> x) -> st<X> {
            return tick<X>(std::move(x));
          },
          get)(UINT64_C(6)).first;

  /// The call's result kept, and given to a function that takes the family.
  template <typename A, typename F>
  static uint64_t run(F &&f, const std::type_identity_t<st<A>> &m, uint64_t s) {
    auto [a, s_] = m(s);
    return f(std::move(a)) * 7 + s_;
  }

  static inline const uint64_t t5 = run<uint64_t>(
      [](uint64_t x) { return x; },
      compose<st<crane::obj>, st<crane::obj>, st<crane::obj>, uint64_t>(
          []<typename X>(std::type_identity<X>,
                         std::type_identity_t<st<X>> x) -> st<X> {
            return tick<X>(std::move(x));
          },
          []<typename X>(std::type_identity<X>,
                         std::type_identity_t<st<X>> x) -> st<X> {
            return tick<X>(std::move(x));
          },
          [](uint64_t s) { return std::make_pair(s + 9, s); }),
      6);
  static inline const uint64_t t6 = []() {
    rd<uint64_t> m = one<rd<crane::obj>, rd<crane::obj>, uint64_t>(
        []<typename X>(std::type_identity<X>,
                       std::type_identity_t<rd<X>> x) -> rd<X> {
          return later<X>(std::move(x));
        },
        [](uint64_t s) { return s * 3; });
    return m(UINT64_C(1)) + m(UINT64_C(2));
  }();
};
