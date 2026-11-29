#pragma once

#include "fn.h"
#include "obj.h"
#include <cstdint>
#include <type_traits>

struct Rank1PolymorphicDefinition {
  /// A top-level definition whose type is forall A, ... erases its whole
  /// signature to std::any, but the call sites pass concrete types unboxed.
  using church =
      crane::fn<crane::obj(crane::fn<crane::obj(crane::obj)>, crane::obj)>;

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1> &&
             std::is_invocable_r_v<T1, F0 &, const T1 &>
  static T1 three(F0 &&f, const T1 &x) {
    return f(f(f(x)));
  }

  template <typename F0> static uint64_t to_nat(F0 &&c) {
    return c(
        std::type_identity<uint64_t>{},
        [](uint64_t x) { return (x + 1); },
        UINT64_C(0));
  }

  template <typename F0> static bool to_bool(F0 &&c) {
    return c(
        std::type_identity<bool>{},
        [](bool _x0) -> bool { return !(_x0); },
        false);
  }

  static inline const uint64_t total =
      to_nat([]<typename A>(std::type_identity<A>,
                            const std::type_identity_t<crane::fn<A(A)>> &x0_,
                            const A &x1_)
                  -> A { return three<A>(x0_, x1_); }) +
      (to_bool([]<typename A>(std::type_identity<A>,
                              const std::type_identity_t<crane::fn<A(A)>> &x0_,
                              const A &x1_)
                    -> A { return three<A>(x0_, x1_); }) ? UINT64_C(10)
                                                         : UINT64_C(20));
};
