#pragma once
/// @file
/// Regression (Ephyra round 33): the `Z` literal `-2^63` under the ZInt
/// mapping compiles and is `INT64_MIN`.  It was written
/// `INT64_C(-9223372036854775808)`, the negation of a literal one past
/// `INT64_MAX`, which clang rejects under `-Werror`; the least value of a
/// signed type is now one less than the value after it,
/// `(INT64_C(-9223372036854775807) - 1)`.

#include <cstdint>

/// Every definitions and early properties about binary integers
/// are placed in a module `Z` for qualification purpose.
struct Z {};

struct ZInt64MinLiteral {
  static constexpr int64_t int64_min = (INT64_C(-9223372036854775807) - 1);
  static bool is_min(int64_t x);
  static int64_t above_min(int64_t x);
};
