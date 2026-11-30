#pragma once
/// @file

#include <cstdint>

/// Every definitions and early properties about binary integers
/// are placed in a module `Z` for qualification purpose.
struct Z {};

/// A comparison of one variable with itself under the mappings whose
/// guards compare their operands: <tt>Z\.geb z z</tt> would print `z >= z` and
/// <tt>PrimInt63\.eqb i i</tt> `i == i`, which -Wtautological-compare rejects
/// under -Werror. Core folds each to its value, as it does <tt>Nat\.leb n
/// n</tt>
/// (self_comparison_werror).
struct SelfComparisonMappedWerror {
  static bool z_ge_self(int64_t _x);
  static bool z_gt_self(int64_t _x);
  static bool i_eq_self(int64_t _x);
  static bool i_le_self(int64_t _x);
  static bool i_lt_self(int64_t _x);
};
