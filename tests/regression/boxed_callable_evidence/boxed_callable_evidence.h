#pragma once
/// @file
/// Two-argument callables stored where their type is erased -- as a dependent
/// pair's second component and in a record field -- are boxed whole, as one
/// curried callable from box to box. Each is read back directly, through a
/// local, and through the field, both one argument at a time and passed where
/// the two-argument signature is expected. A read at that signature is
/// recovered by the tolerant caster whatever stored the callable, so no read
/// here depends on seeing the box being built; under CRANE_CHECK_IR a direct
/// cast at such a signature is a violation
/// (`Cpp_passes.Erasure.check_boxed_callable_reads`).

#include "crane_fn.h"
#include <cstdint>
#include <functional>
#include <stdexcept>
#include <type_traits>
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

struct BoxedCallableEvidence {
  using T = crane::obj;
  static inline const SigT<bool, T> adder = SigT<bool, T>::existt(
      true,
      crane_erase_fn([](const crane::obj &_any_x, const crane::obj &_any_y) {
        uint64_t y = crane::any_cast<uint64_t>(_any_y);
        uint64_t x = crane::any_cast<uint64_t>(_any_x);
        return x + y * 2;
      }));
  static inline const uint64_t direct = []() {
    const auto &_sv = adder;
    const auto &[x, n] = _sv;
    if (x) {
      return crane::any_cast<uint64_t>(
          crane::any_cast<crane::fn<crane::obj(crane::obj)>>(crane::any_cast<
              crane::fn<crane::obj(crane::obj)>>(n)(UINT64_C(1)))(UINT64_C(2)));
    } else {
      return crane::any_cast<uint64_t>(n);
    }
  }();
  static inline const uint64_t via_let = []() {
    SigT<bool, T> p = adder;
    auto &[x, n] = p;
    if (std::move(x)) {
      return crane::any_cast<uint64_t>(
          crane::any_cast<crane::fn<crane::obj(crane::obj)>>(
              crane::any_cast<crane::fn<crane::obj(crane::obj)>>(std::move(n))(
                  UINT64_C(3)))(UINT64_C(4)));
    } else {
      return crane::any_cast<uint64_t>(std::move(n));
    }
  }();

  struct holder {
    bool tag;
    T payload;
  };

  static inline const holder held = holder{
      true, crane_erase_fn([](uint64_t x, uint64_t y) { return x * 10 + y; })};
  static inline const uint64_t via_field = []() {
    bool tag0 = held.tag;
    crane::obj n = held.payload;
    if (tag0) {
      return crane::any_cast<uint64_t>(
          crane::any_cast<crane::fn<crane::obj(crane::obj)>>(crane::any_cast<
              crane::fn<crane::obj(crane::obj)>>(n)(UINT64_C(5)))(UINT64_C(6)));
    } else {
      return crane::any_cast<uint64_t>(n);
    }
  }();

  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, uint64_t &, uint64_t &>
  static uint64_t app2(F &&g, uint64_t x, uint64_t x0) {
    return g(x, x0);
  }

  static inline const uint64_t passed_direct = []() {
    const auto &_sv = adder;
    const auto &[x, n] = _sv;
    if (x) {
      return app2(crane_any_cast<crane::fn<uint64_t(uint64_t, uint64_t)>>(n), 1,
                  2);
    } else {
      return crane::any_cast<uint64_t>(n);
    }
  }();
  static inline const uint64_t passed_via_let = []() {
    const auto &_sv = adder;
    const auto &[x, n] = _sv;
    if (x) {
      crane::fn<uint64_t(uint64_t, uint64_t)> g =
          crane_any_cast<crane::fn<uint64_t(uint64_t, uint64_t)>>(n);
      return app2(std::move(g), 3, 4);
    } else {
      return crane::any_cast<uint64_t>(n);
    }
  }();
  static inline const uint64_t passed_via_field = []() {
    bool tag0 = held.tag;
    crane::obj n = held.payload;
    if (tag0) {
      return app2(crane_any_cast<crane::fn<uint64_t(uint64_t, uint64_t)>>(n), 5,
                  6);
    } else {
      return crane::any_cast<uint64_t>(n);
    }
  }();
};
