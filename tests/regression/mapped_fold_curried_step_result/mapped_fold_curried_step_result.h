#pragma once
/// @file
/// A fold mapped inline (`Mapping.DequeList`) whose accumulator is a function
/// `twice` takes curried: the step states its result, the accumulator, at the
/// grouping its body is written at. Found by cranefuzz (FZ_FUN_POLY). Expected:
/// compiles; `t1 = 73`, `t2 = 5`.

#include "fn.h"
#include <cstdint>
#include <deque>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>

struct MappedFoldCurriedStepResult {
  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A> &&
             std::is_invocable_r_v<A, F &, const A &>
  static A twice(F &&f, const A &x) {
    return f(f(x));
  }

  /// The step answers a new function.
  static std::optional<uint64_t> shifted(uint64_t x);
  /// The step answers its accumulator.
  static std::optional<uint64_t> kept(uint64_t x);
  static uint64_t get(std::optional<uint64_t> o);
  static inline const uint64_t t1 = get(shifted(3));
  static inline const uint64_t t2 = get(kept(3));
};
