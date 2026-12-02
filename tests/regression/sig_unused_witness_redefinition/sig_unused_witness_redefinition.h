#pragma once
/// @file
/// Ephyra round 41: matches on one `sig` whose witness is unread, in two
/// sibling `let`s. Each match binds the witness by reference under a fallback
/// name, and the two `let`s are lowered into one scope:
/// `const uint64_t &_x0 = h;` was declared twice (clang: redefinition of
/// '_x0'). A lone branch of a mapping's match is now its statements, which
/// declare only the binders it reads. Expected: `t = 7`.

#include <cstdint>

struct SigUnusedWitnessRedefinition {
  static uint64_t f(uint64_t h);
  static inline const uint64_t t = f(UINT64_C(1));
};
