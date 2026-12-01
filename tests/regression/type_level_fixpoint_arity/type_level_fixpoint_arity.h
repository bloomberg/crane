#pragma once
/// @file

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <cstdint>
#include <type_traits>

struct TypeLevelFixpointArity {
  /// A type computed by a fixpoint over a `nat` loses its arity, so values
  /// built at one arity are read back at another.
  using nfun = crane::obj;
  static nfun constN(uint64_t n, uint64_t v);

  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t &>
  static uint64_t apply1(F0 &&f, uint64_t x0_) {
    return f(x0_);
  }

  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t &, uint64_t &>
  static uint64_t apply2(F0 &&f, uint64_t x0_, uint64_t x1_) {
    return f(x0_, x1_);
  }

  static inline const uint64_t total =
      crane::any_cast<uint64_t>(constN(UINT64_C(0), UINT64_C(7))) +
      apply1(crane_any_cast<crane::fn<uint64_t(uint64_t)>>(
          constN(UINT64_C(1), UINT64_C(8))),
             UINT64_C(0)) +
      apply2(crane_any_cast<crane::fn<uint64_t(uint64_t, uint64_t)>>(
          constN(UINT64_C(2), UINT64_C(9))),
             UINT64_C(0), UINT64_C(0));
};
