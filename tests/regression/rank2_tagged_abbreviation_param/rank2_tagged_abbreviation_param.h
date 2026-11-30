#pragma once
/// @file
/// A monad morphism over an abbreviation of a function type, `rd X := nat ->
/// X`: the generic lambda passed for `h` takes its type tag and a
/// `rd<X>`, which is a `crane::fn<X(uint64_t)>`.  Fixed: only a parameter
/// written as a function type was kept out of deduction, so `rd<X>` took
/// part in it, and the lambda argument `h` is called with deduced nothing
/// ("no matching function for call to object").  Every parameter but the
/// deducing one now spells `X` in a non-deduced context.

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct Nat {
  static bool even(uint64_t n);
};

struct Rank2TaggedAbbreviationParam {
  template <typename a> using rd = crane::fn<a(uint64_t)>;

  template <typename T1> static rd<T1> mm(std::type_identity_t<rd<T1>> r) {
    return [=, r = std::move(r)](uint64_t s) { return r(s + 2); };
  }

  template <typename F0> static uint64_t hoist(F0 &&h) {
    return h(std::type_identity<uint64_t>{}, [](uint64_t s) { return s + 3; })(
        UINT64_C(1)) +
           (h(std::type_identity<bool>{}, Nat::even)(UINT64_C(0)) ? UINT64_C(1)
                                                                  : UINT64_C(0));
  }

  static inline const uint64_t t_1 =
      hoist([]<typename X>(std::type_identity<X>,
                           std::type_identity_t<rd<X>> x0_) -> rd<X> {
        return mm<X>(std::move(x0_));
      });
};
