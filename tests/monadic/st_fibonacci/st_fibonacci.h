#pragma once
/// @file
/// Fibonacci with two ST references updated in a loop (after
/// https://wiki.haskell.org/Monad/ST), next to the pure definition.
/// `STFibonacciProofs` shows that the two agree.

#include "small_vector.h"
#include <atomic>
#include <crane_itree.h>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

/// Implementation of `NAxiomsSig` by `nat`
struct Nat {};

struct STFibonacci {
  /// fib_ST at the C++ references, its loop unfolded in place.
  static uint64_t fib_ST(uint64_t n);
  /// fib_fun, unfolded so it extracts here.
  static uint64_t fib_fun(uint64_t n);
};
