#pragma once
/// @file

#include "crane_fn.h"
#include "obj.h"
#include <cstdint>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A, typename P> struct SigT;

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename CraneU0, typename CraneU1>
  operator SigT<CraneU0, CraneU1>() const {
    return {[&]() -> CraneU0 {
              if constexpr (crane_convertible<CraneU0, const A &>) {
                return crane_convert<CraneU0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> CraneU1 {
              if constexpr (crane_convertible<CraneU1, const P &>) {
                return crane_convert<CraneU1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }
};

struct AnyCastNested {
  template <typename a = void> using payload_ty = crane::obj;

  template <typename T1>
  static T1 extract_a(const SigT<uint64_t, payload_ty<T1>> &s) {
    const auto &[x0, a1] = s;
    if (x0 <= 0) {
      const auto &[_, rest] =
          crane::any_cast<std::pair<crane::obj, crane::obj>>(a1);
      const auto &[_, v] =
          crane::any_cast<std::pair<crane::obj, crane::obj>>(rest);
      return crane_any_cast<T1>(v);
    } else {
      uint64_t _x = x0 - 1;
      return crane_any_cast<T1>(crane_any_cast<T1>(a1));
    }
  }

  static uint64_t test_extract(uint64_t x);
};
