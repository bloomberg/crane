#pragma once
/// @file
/// A monadic bind of a conditional whose value is never read (`y`) is not kept
/// as a variable only assigned ("variable set but not used" under the test
/// suite's `-Werror`), although an enclosing scope declares another unused
/// binding (`b`) under the same fallback name: dead stores are decided per
/// declaration, not per name. Variant of `unused_let_local_fix_werror`. Found
/// by cranefuzz (round 50, FZ_ST FZ_ARRAYS mode, seed 50010). Expected:
/// compiles; `t = 1`.

#include <cstdint>

struct StUnusedBindSameNameWerror {
  static uint64_t p(uint64_t n);
  static inline const uint64_t t = []() { return p(3); }();
};
