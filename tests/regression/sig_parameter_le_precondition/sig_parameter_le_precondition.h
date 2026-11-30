#pragma once
/// @file
/// Crane bug: a `sig` parameter whose predicate is `m <= n` trips
/// `-Werror,-Wunused-parameter`.  The predicate is rendered into a
/// precondition comment through `le`'s mapping template, which names `n`
/// `_x` for the comment and leaves a `%1` placeholder unsubstituted --
/// `// Precondition: _x <= %1` -- and `_x`, which the body never reads, is
/// left as a named parameter: "unused parameter '_x'".  `{m | m + k <= n}`
/// leaves the parameter unnamed and compiles.

#include <cassert>
#include <cstdint>

struct SigParameterLePrecondition {
  static uint64_t get(uint64_t _x, uint64_t x0_);
  static uint64_t get2(uint64_t _x, uint64_t x0_);
  static inline const uint64_t result =
      get(UINT64_C(5), UINT64_C(3)) + get2(UINT64_C(0), UINT64_C(2));
};
