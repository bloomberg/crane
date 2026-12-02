#pragma once
/// @file

#include "fn.h"
#include <concepts>
#include <cstdint>
#include <utility>

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: a generated program, shrunk by ephyra and reduced by hand.
///
/// In a polymorphic definition with a class constraint, composing two let-bound
/// lambdas (`cf (cg c)` where `cg : nat -> A`) prints a type that names `T1`
/// outside any template: "use of undeclared identifier 'T1'".

template <typename I, typename A>
concept Sz = requires {
  { I::sz(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};

struct PolyComposedLambdaTparam {
  struct sz_bool {
    constexpr static uint64_t sz(bool b) {
      if (b) {
        return 1;
      }
      return 0;
    }
  };

  static_assert(Sz<sz_bool, bool>);

  template <typename SzI, typename A>
    requires Sz<SzI, A>
  static std::pair<bool, uint64_t> f(A a, uint64_t x) {
    crane::fn<std::pair<bool, uint64_t>(A)> cf =
        [](const A &) { return std::make_pair(true, UINT64_C(0)); };
    crane::fn<A(uint64_t)> cg = [=, a = std::move(a)](uint64_t) { return a; };
    return cf(cg(x));
  }

  static inline const uint64_t t =
      f<sz_bool, bool>(true, 3).second +
      (f<sz_bool, bool>(false, 4).first ? UINT64_C(1) : UINT64_C(0));
};
