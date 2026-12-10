#pragma once
/// @file
/// Test sigma type precondition extraction.

#include "saturating.h"
#include <cassert>
#include <cstdint>
#include <numeric>

/// Implementation of `NAxiomsSig` by `nat`.
struct Nat {
  /// We provide here some bitwise operations for unary numbers. Some might be
  /// really naive, they are just there for fulfilling the same interface as
  /// other for natural representations. As soon as binary representations such
  /// as NArith are available, it is clearly better to convert to/from them and
  /// use their ops.
  static uint64_t div2(uint64_t n);
};

struct SigmaAssert {
  static uint64_t safe_pred(uint64_t n);
  static uint64_t safe_div2(uint64_t n);
  static inline const uint64_t test_pred = safe_pred(UINT64_C(5));
  static inline const uint64_t test_div2 = safe_div2(UINT64_C(4));
};
