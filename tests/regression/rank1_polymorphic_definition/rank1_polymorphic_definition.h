#pragma once
/// @file

#include "fn.h"
#include "obj.h"
#include <cstdint>
#include <type_traits>

struct Rank1PolymorphicDefinition {
  /// A top-level definition whose type is `forall A, ...` erases its whole
  /// signature to `std::any`, but the call sites pass concrete types unboxed.
  using church =
      crane::fn<crane::obj(crane::fn<crane::obj(crane::obj)>, crane::obj)>;

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A> &&
             std::is_invocable_r_v<A, F &, const A &>
  static A three(F &&f, const A &x) {
    return f(f(f(x)));
  }

  template <typename F> static uint64_t to_nat(F &&c) {
    return c(
        std::type_identity<uint64_t>{},
        [](uint64_t x) { return x + 1; },
        UINT64_C(0));
  }

  template <typename F> static bool to_bool(F &&c) {
    return c(
        std::type_identity<bool>{},
        [](bool _x0) -> bool { return !_x0; },
        false);
  }

  static inline const uint64_t total =
      to_nat([]<typename A>(std::type_identity<A>,
                            const std::type_identity_t<crane::fn<A(A)>> &x,
                            const std::type_identity_t<A> &x0) -> A {
        return three<A>(x, x0);
      }) +
      (to_bool([]<typename A>(std::type_identity<A>,
                              const std::type_identity_t<crane::fn<A(A)>> &x,
                              const std::type_identity_t<A> &x0) -> A {
         return three<A>(x, x0);
       }) ? UINT64_C(10) : UINT64_C(20));
};
