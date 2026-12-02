#pragma once
/// @file

#include "crane_fn.h"
#include <utility>
#include <variant>

/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool_ { TRUE_, FALSE_ };

struct TypeIndexedInductiveProbe {
  /// Regression test for type-indexed inductives with erased type parameters.
  ///
  /// Inductive TypeIndexedInductiveProbe::wrap is indexed by a `Set`; the type
  /// parameter `A` is erased in C++, so the field `d_a` is typed `std::any`.
  /// When matching `w : wrap bool` at the concrete index `bool`, the branch
  /// body `b` must be recovered via `std::any_cast<Bool0>`. Previously Crane
  /// emitted a bare `return d_a` instead, causing a compile error: error: no
  /// viable conversion from 'std::any' to 'const Bool0'
  struct wrap {
    // DATA
    crane::obj a;

    // ACCESSORS
    wrap clone() const { return {a}; }

    // CREATORS
    static wrap wrap0(crane::obj a) { return {std::move(a)}; }
  };

  template <typename P, typename F0>
  static P wrap_rect(F0 &&f, const wrap &w0) {
    const auto &[a] = w0;
    return crane_any_cast<P>(
        crane_call_erased(f, crane_any_cast<crane::obj>(a)));
  }

  template <typename P, typename F0> static P wrap_rec(F0 &&f, const wrap &w0) {
    const auto &[a] = w0;
    return crane_any_cast<P>(
        crane_call_erased(f, crane_any_cast<crane::obj>(a)));
  }

  static inline const wrap w = wrap::wrap0(Bool_::TRUE_);
  static inline const Bool_ sample = []() {
    const auto &_sv = w;
    const auto &[b] = _sv;
    return crane::any_cast<Bool_>(b);
  }();
};
