#pragma once
/// @file
/// Crane bounds the nesting depth of generated initialisers (src/cpp_depth.ml)
/// so clang's parser limits are not reached, but a chain of binary operators is
/// not bounded: it is emitted fully parenthesised on one line, and clang
/// rejects a bracket nesting level above 1024.  A long arithmetic chain in the
/// source therefore cannot be compiled.

#include <cstdint>
#include <utility>

struct DeepArithNesting {
  /// 1200 additions: deeper than clang's 1024-bracket limit.
  static uint64_t bump(uint64_t x);
  static inline const uint64_t answer = bump(UINT64_C(0));
};
