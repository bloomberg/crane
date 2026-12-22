#pragma once
/// @file
/// Dead stores are decided per binder, whatever kind of binder shares a name:
/// `z` is never read, an enclosing scope has another unused binding, `b`, of
/// the same fallback name, and the local fixpoint `h` has an unused parameter
/// of that name as well. Each is named apart in its own scope before dead
/// stores are dropped, so `z`'s variable goes and the code compiles under the
/// test suite's `-Werror`. Found by cranefuzz (round 53, FZ_ST FZ_GLOBAL mode,
/// seed 53009). Expected: compiles; `t = 9`.

#include <algorithm>
#include <cstdint>
#include <span>
#include <vector>

struct StUnusedBindLocalFixParamWerror {
  static uint64_t p();
  static inline const uint64_t t = p();
};
