#pragma once
/// @file

#include "crane_fn.h"
#include <cstdint>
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

  template <typename U0, typename U1> operator SigT<U0, U1>() const {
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

struct ErasedUnitResult {
  static void touch(uint64_t _x);
  static inline const SigT<crane::obj, crane::obj> packed =
      SigT<crane::obj, crane::obj>::existt(crane::obj(),
                                           crane_erase_global<touch>());
  static inline const SigT<crane::obj, crane::obj> boxed =
      SigT<crane::obj, crane::obj>::existt(crane::obj(),
                                           crane_erase_global<touch>());

  template <typename A, typename F> static void run_twice(F &&f, const A &x) {
    f(x);
  }

  static bool is_tt();
  static bool
  through_sig(const SigT<crane::obj, std::pair<crane::obj, crane::obj>> &p);
  static inline const bool check =
      through_sig(SigT<crane::obj, std::pair<crane::obj, crane::obj>>::existt(
          crane::obj(),
          std::make_pair(
              crane::obj(crane_erase_fn([](const uint64_t &_wa0) {
                touch(_wa0);
                return std::monostate{};
              })),
              crane::obj(UINT64_C(3)))));
};
