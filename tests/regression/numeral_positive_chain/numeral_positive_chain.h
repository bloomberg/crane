#pragma once
/// @file
/// A `positive` registered as a numeral: its literals are binary chains, not
/// Peano ones, though `xO` is its last unary constructor and `xH` its last
/// nullary one.

#include <cstdint>

struct NumeralPositiveChain {
  static constexpr uint64_t two = UINT64_C(2);
  static constexpr uint64_t four = UINT64_C(4);
  static constexpr uint64_t five = UINT64_C(5);
  static constexpr uint64_t six = UINT64_C(6);
};
