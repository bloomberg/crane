#pragma once
/// @file

#include "small_vector.h"
#include <cstdint>
#include <utility>
#include <variant>

struct LoopifyGapIfCondition {
  static uint64_t parity(uint64_t n);
};
