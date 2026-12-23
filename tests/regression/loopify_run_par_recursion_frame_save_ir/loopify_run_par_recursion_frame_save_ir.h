#pragma once
/// @file
/// Under `Loopify` a recursive function computes one half in parallel with
/// `async (sum k)` and calls itself for the other after `get_thread`: the frame
/// saves the future. Found by cranefuzz round 59 (hand probe). Expected:
/// `t = 8`.

#include "shared_block.h"
#include "small_vector.h"
#include <cstdint>
#include <future>
#include <utility>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

struct LoopifyRunParRecursionFrameSaveIr {
  static uint64_t sum(uint64_t d, uint64_t n);
  static inline const uint64_t t = sum(2, 1);
};
