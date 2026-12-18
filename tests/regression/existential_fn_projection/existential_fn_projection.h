#pragma once
/// @file
/// The second component of a `sigT` is stored at the erased type `std::any`,
/// because the first component is a `Type`. Projecting it out therefore has to
/// cast it back to the type the projection's position expects. It does not: the
/// `std::any` is used directly, as a callee when the payload is a function and
/// as a value when it is data.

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

  P projT2() const {
    const auto &[_, h] = *this;
    return h;
  }
};

struct ExistentialFnProjection {
  static inline const SigT<crane::obj, crane::obj> measurer =
      SigT<crane::obj, crane::obj>::existt(
          crane::obj(),
          crane_erase_fn([](const crane::obj &_any_x) -> uint64_t {
            uint64_t x = crane::any_cast<uint64_t>(_any_x);
            return crane::any_cast<uint64_t>(x) + UINT64_C(1);
          }));
  static inline const uint64_t measured = crane::any_cast<uint64_t>(
      crane::any_cast<crane::fn<crane::obj(crane::obj)>>(measurer.projT2())(
          crane::obj(UINT64_C(4))));
  static inline const SigT<crane::obj,
                           std::pair<crane::obj, crane::obj>> tagged =
      SigT<crane::obj, std::pair<crane::obj, crane::obj>>::existt(
          crane::obj(),
          std::make_pair(crane::obj(UINT64_C(7)), crane::obj(UINT64_C(8))));
  static inline const uint64_t tag = crane::any_cast<uint64_t>(
      crane_any_cast<std::pair<crane::obj, crane::obj>>(tagged.projT2())
          .second);
};
