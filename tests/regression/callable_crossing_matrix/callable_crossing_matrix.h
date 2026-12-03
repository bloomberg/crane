#pragma once
/// @file
/// Callables crossing between spellings (the matrix of
/// unit_tests/coercion_decide_test.ml): each kind of source -- a global
/// declared flat, a curried local, a lambda, the value of a let, of a match, of
/// a local fixpoint applied partially, of an inline mapping -- put in each kind
/// of slot -- a declared parameter, a type-variable parameter, an inline
/// mapping's `auto`, a loop variable (a fold's accumulator), a return, a let, a
/// record field, an erased slot (a dependent pair's witness) -- at two and
/// three arguments. The suite compiles with `CRANE_STRICT_ARITY`, so a crossing
/// lowering misses is a compile error.

#include "fn.h"
#include <cstdint>
#include <type_traits>

struct CallableCrossingMatrix {
  static uint64_t add2(uint64_t n, uint64_t m);
  static uint64_t add3(uint64_t a, uint64_t b, uint64_t c);

  template <typename A> static A idp(A x) { return x; }

  /// Slots.
  template <typename F> static uint64_t at_param2(F &&f) {
    return f(UINT64_C(1), UINT64_C(2));
  }

  template <typename F> static uint64_t at_param3(F &&f) {
    return f(UINT64_C(1), UINT64_C(2), UINT64_C(3));
  }

  template <typename F> static uint64_t at_tvar2(F &&f) {
    return idp<crane::fn<uint64_t(uint64_t, uint64_t)>>(f)(UINT64_C(1),
                                                           UINT64_C(2));
  }

  template <typename F> static uint64_t at_tvar3(F &&f) {
    return idp<crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)>>(f)(
        UINT64_C(1), UINT64_C(2), UINT64_C(3));
  }

  template <typename F> static uint64_t at_auto2(F &&f) {
    return crane::fn<uint64_t(uint64_t, uint64_t)>(f)(UINT64_C(1), UINT64_C(2));
  }

  template <typename F> static uint64_t at_auto3(F &&f) {
    return crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)>(f)(
        UINT64_C(1), UINT64_C(2), UINT64_C(3));
  }

  template <typename F> static uint64_t at_loop2(F &&f) {
    return f(UINT64_C(1), UINT64_C(2));
  }

  template <typename F> static uint64_t at_loop3(F &&f) {
    return f(UINT64_C(1), UINT64_C(2), UINT64_C(3));
  }

  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, uint64_t &, uint64_t &>
  static uint64_t at_return2(F &&f, uint64_t x, uint64_t x0) {
    return f(x, x0);
  }

  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, uint64_t &, uint64_t &,
                                   uint64_t &>
  static uint64_t at_return3(F &&f, uint64_t x, uint64_t x0, uint64_t x1) {
    return f(x, x0, x1);
  }

  template <typename F> static uint64_t at_let2(F &&f) { return at_param2(f); }

  template <typename F> static uint64_t at_let3(F &&f) { return at_param3(f); }

  struct holder2 {
    crane::fn<uint64_t(uint64_t, uint64_t)> h2;
  };

  struct holder3 {
    crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)> h3;
  };

  template <typename F> static uint64_t at_field2(F &&f) {
    return at_param2(f);
  }

  template <typename F> static uint64_t at_field3(F &&f) {
    return at_param3(f);
  }

  template <typename F> static uint64_t at_erased2(F &&f) {
    return 0 + f(UINT64_C(1), UINT64_C(2));
  }

  /// Sources.
  static uint64_t curried2(uint64_t n, uint64_t m);
  static uint64_t curried3(uint64_t a, uint64_t b, uint64_t c);
  static uint64_t src_lambda2(uint64_t n, uint64_t m);
  static uint64_t src_let2(uint64_t n, uint64_t a, uint64_t b);
  static uint64_t src_match2(uint64_t n, uint64_t x, uint64_t x0);
  static uint64_t src_fix2(uint64_t m, uint64_t a, uint64_t b);
  static uint64_t src_fix3(uint64_t m, uint64_t a, uint64_t b, uint64_t c);
  static uint64_t src_mapping2(uint64_t a, uint64_t x);

  template <typename F> static uint64_t sum2(F &&slot) {
    return slot(add2) + slot(curried2) + slot(src_lambda2) +
           slot([](uint64_t _x0, uint64_t _x1) -> uint64_t {
             return src_let2(0, _x0, _x1);
           }) +
           slot([](uint64_t _x0, uint64_t _x1) -> uint64_t {
             return src_match2(0, _x0, _x1);
           }) +
           slot([](uint64_t _x0, uint64_t _x1) -> uint64_t {
             return src_fix2(1, _x0, _x1);
           }) +
           slot(src_mapping2);
  }

  template <typename F> static uint64_t sum3(F &&slot) {
    return slot(add3) + slot(curried3) +
           slot([](uint64_t a, uint64_t b, uint64_t c) { return a + b + c; }) +
           slot([](uint64_t _x0, uint64_t _x1, uint64_t _x2) -> uint64_t {
             return src_fix3(1, _x0, _x1, _x2);
           });
  }

  static inline const uint64_t r2_param =
      sum2([](crane::fn<uint64_t(uint64_t, uint64_t)> _ec0) {
        return at_param2(_ec0);
      });
  static inline const uint64_t r2_tvar = sum2([](
      crane::fn<uint64_t(uint64_t, uint64_t)> _ec0) { return at_tvar2(_ec0); });
  static inline const uint64_t r2_auto = sum2([](
      crane::fn<uint64_t(uint64_t, uint64_t)> _ec0) { return at_auto2(_ec0); });
  static inline const uint64_t r2_loop = sum2([](
      crane::fn<uint64_t(uint64_t, uint64_t)> _ec0) { return at_loop2(_ec0); });
  static inline const uint64_t r2_return =
      sum2([](const crane::fn<uint64_t(uint64_t, uint64_t)> &f) {
        return at_return2(f, 1, 2);
      });
  static inline const uint64_t r2_let = sum2([](
      crane::fn<uint64_t(uint64_t, uint64_t)> _ec0) { return at_let2(_ec0); });
  static inline const uint64_t r2_field =
      sum2([](crane::fn<uint64_t(uint64_t, uint64_t)> _ec0) {
        return at_field2(_ec0);
      });
  static inline const uint64_t r2_erased =
      sum2([](crane::fn<uint64_t(uint64_t, uint64_t)> _ec0) {
        return at_erased2(_ec0);
      });
  static inline const uint64_t r3_param =
      sum3([](crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)> _ec0) {
        return at_param3(_ec0);
      });
  static inline const uint64_t r3_tvar =
      sum3([](crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)> _ec0) {
        return at_tvar3(_ec0);
      });
  static inline const uint64_t r3_auto =
      sum3([](crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)> _ec0) {
        return at_auto3(_ec0);
      });
  static inline const uint64_t r3_loop =
      sum3([](crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)> _ec0) {
        return at_loop3(_ec0);
      });
  static inline const uint64_t r3_return =
      sum3([](const crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)> &f) {
        return at_return3(f, 1, 2, 3);
      });
  static inline const uint64_t r3_let =
      sum3([](crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)> _ec0) {
        return at_let3(_ec0);
      });
  static inline const uint64_t r3_field =
      sum3([](crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)> _ec0) {
        return at_field3(_ec0);
      });
};
