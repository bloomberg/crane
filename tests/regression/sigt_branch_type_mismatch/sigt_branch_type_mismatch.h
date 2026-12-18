#pragma once
/// @file

#include "crane_fn.h"
#include <cstdint>
#include <functional>
#include <stdexcept>
#include <utility>
#include <variant>

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename U0, typename U1>
    requires crane_convertible<U0, const A &> &&
             crane_convertible<U1, const P &>
  operator SigT<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const P &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }
};

/// A `sigT` over a boolean-indexed type family whose branches are `nat` and
/// `nat -> nat`: the payload is erased to `std::any`, so the function branch
/// must be called through the canonical erased-callable adapter and its result
/// unboxed.
struct SigtBranchTypeMismatch {
  static inline const SigT<bool, crane::obj> pack =
      SigT<bool, crane::obj>::existt(
          false, crane_erase_fn([](const crane::obj &_any_n) {
            uint64_t n = crane::any_cast<uint64_t>(_any_n);
            return n + 7;
          }));
  static inline const uint64_t go = []() {
    const auto &_sv = pack;
    const auto &[x, f] = _sv;
    if (crane::any_cast<bool>(x)) {
      return crane::any_cast<uint64_t>(f);
    } else {
      return crane::any_cast<uint64_t>(
          crane::any_cast<crane::fn<crane::obj(crane::obj)>>(f)(UINT64_C(1)));
    }
  }();
};
