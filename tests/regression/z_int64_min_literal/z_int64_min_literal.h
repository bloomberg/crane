#pragma once

#include <cstdint>

struct Z {};

struct ZInt64MinLiteral {
  static constexpr int64_t int64_min = (INT64_C(-9223372036854775807) - 1);
  static bool is_min(int64_t x);
  static int64_t above_min(int64_t x);
};
