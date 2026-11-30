#pragma once
/// @file
/// Regression test for ITree-based effect composition.
///
/// Verifies that `parE` and `consoleE` compose correctly via `+'`
/// and generate valid C++ with both `std::async` and `std::cout`.

#include "fn.h"
#include "shared_block.h"
#include <cstdint>
#include <future>
#include <iostream>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

struct EffectCompose {
  /// Spawn a future that doubles a number, retrieve the result.
  static uint64_t par_double(uint64_t n);
  /// Use parE to compute two values in parallel and add them.
  static uint64_t par_add(uint64_t a, uint64_t b);
  /// Parallel computation with IO: compute then print.
  static uint64_t par_compute_and_greet(uint64_t n);
};
