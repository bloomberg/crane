#pragma once
/// @file
/// Found by Ephyra round 23. A variant of `deque_fold_function_acc`
/// (round 20, fixed for a one-argument function accumulator): under
/// <tt>Mapping\.DequeList</tt>, `fold_right` with a two-argument accumulator
/// `nat -> bool -> nat`.
/// Expected: compiles, `result = 6`.
/// Fixed: "no viable overloaded '='" at `_a = _f( *_it, _a)`. The initial
/// value was wrapped as <tt>crane::fn([](uint64_t x) { return [=](bool b)
/// \.\.\.; })</tt>, so class template argument deduction made the accumulator a
/// `crane::fn` whose result is that inner closure's own type, while the
/// step returns `crane::fn<crane::fn<uint64_t(bool)>(uint64_t)>`-shaped
/// values. The wrap now names the type variable's instantiation, curried as
/// a type variable spells it, and the call's result, which the mapping
/// yields from that accumulator, is applied one argument at a time.

#include "fn.h"
#include <cstdint>
#include <deque>
#include <utility>

struct DequeFoldCurriedAcc {
  static uint64_t g(const std::deque<uint64_t> &l, uint64_t x0_, bool x1_);
  static inline const uint64_t result = g(
      [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(UINT64_C(1), [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(UINT64_C(2), std::deque<uint64_t>{})),
      UINT64_C(3),
      true);
};
