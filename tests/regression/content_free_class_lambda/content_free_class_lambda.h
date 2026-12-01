#pragma once
/// @file
/// A term of a class that holds only types -- the <tt>ST\.Refs</tt> or
/// <tt>STM\.TVars</tt> a program is polymorphic in -- is no C++ value: its
/// binder
/// is no parameter of a declaration, a lambda or a function type, and no
/// call passes it.  `fun R => st_prog R 3` is a closure of no parameters,
/// `crane::fn<uint64_t()>` stored, run where it is called: a lambda, a
/// partial application, a stored one, one passed on, one applied to the
/// library's <tt>ST\.cpp_refs</tt> or to a bound class value. Expected: 8 13 8
/// 13
/// 5 6 7 18.

#include "fn.h"
#include "shared_block.h"
#include <crane_itree.h>
#include <cstdint>
#include <stm_adapter.h>
#include <string>
#include <string_view>
#include <utility>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

struct ContentFreeClassLambda {
  /// An ST program: `n + 5` through a reference.
  static uint64_t st_prog(uint64_t n);
  /// An STM program: `n + 10` through a TVar.
  static uint64_t stm_prog(uint64_t n);
  /// Lambdas.
  static inline const uint64_t st_lambda =
      []() { return st_prog(UINT64_C(3)); }();
  static inline const uint64_t stm_lambda =
      []() { return stm_prog(UINT64_C(3)); }();
  /// Partial applications of a global.
  static uint64_t st_partial(uint64_t n);
  static uint64_t stm_partial(uint64_t n);
  /// A program stored in a pair and taken out.
  static inline const std::pair<crane::fn<uint64_t()>, uint64_t> stored =
      std::make_pair(
          crane::fn<uint64_t()>([]() { return st_prog(UINT64_C(0)); }),
          UINT64_C(1));
  static inline const uint64_t st_stored = stored.first();

  /// A program passed through a function.
  template <typename F0> static uint64_t pass(F0 &&x0_) { return x0_(); }

  static inline const uint64_t st_passed =
      pass([]() { return st_prog(UINT64_C(1)); });

  /// A program applied to the class value it is polymorphic in: to the one
  /// the library's runner takes, and to a bound one.
  template <typename F0> static uint64_t applied(F0 &&f) { return f(); }

  template <typename F0> static uint64_t twice(F0 &&f) {
    uint64_t x = f();
    uint64_t y = f();
    return x + y;
  }

  static inline const uint64_t st_applied =
      applied([]() { return st_prog(UINT64_C(2)); });
  static inline const uint64_t st_twice = []() {
    return twice([]() { return st_prog(UINT64_C(4)); });
  }();
};
