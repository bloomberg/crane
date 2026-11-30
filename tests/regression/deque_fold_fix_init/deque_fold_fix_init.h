#pragma once
/// @file
/// Found by Ephyra (round 22). A variant left by the round-20 fix of
/// `deque_fold_function_acc`: <tt>List\.fold_left</tt> with a function-typed
/// accumulator under <tt>Mapping\.DequeList</tt>, whose initial value is the
/// result of a local fixpoint (`t_1`) or a let-bound lambda (`t_2`) rather
/// than a lambda literal.
///
/// Expected: compiles; `t_1 = 100 + 10 + 1 + 2 + 3 = 116` and `t_2 = 1`.
///
/// Fixed: compile error "no viable overloaded '='". The round-20 fix
/// wrapped the initial value in <tt>crane::fn(\.\.\.)</tt> only where it was
/// written
/// as a lambda or a function's name; here it is an immediately invoked
/// lambda that defines the fixpoint (or binds `c`) and returns a closure,
/// so the mapping's `auto _a` was still a closure type that the step's
/// closures do not assign to.  An argument of a mapping at a parameter
/// declared at a type variable instantiated at a function type is now
/// wrapped whatever it is written as.

#include "fn.h"
#include <cstdint>
#include <deque>
#include <utility>

struct DequeFoldFixInit {
  static uint64_t compose_all(const std::deque<uint64_t> &l,
                              const std::deque<uint64_t> &base, uint64_t x0_);
  static inline const uint64_t t_1 = compose_all(
      [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(UINT64_C(1), [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(UINT64_C(2), [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(UINT64_C(3), std::deque<uint64_t>{}))),
      [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(UINT64_C(10), std::deque<uint64_t>{}),
      UINT64_C(100));
  /// The same with a let-bound lambda as the initial value.
  static std::deque<uint64_t> with_let(bool b, const std::deque<uint64_t> &x0_);
  static inline const uint64_t t_2 =
      static_cast<uint64_t>(with_let(false, std::deque<uint64_t>{}).size());
};
