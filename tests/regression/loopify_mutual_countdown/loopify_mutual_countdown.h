#pragma once
/// @file

#include <cstdint>

struct LoopifyMutualCountdown {
  /// Loopification handles many self-recursive functions, but this probes a
  /// mutually recursive countdown.  The Rocq computation is total and uses only
  /// bounded numeric values in the C++ test. With <tt>Set Crane Loopify\.</tt>,
  /// Crane
  /// still emits LoopifyMutualCountdown::even_countdown and
  /// LoopifyMutualCountdown::odd_countdown as ordinary mutually
  /// recursive C++ calls instead of a loop, so a deep countdown overflows the
  /// C++
  /// stack.
  static bool even_countdown(uint64_t n);
  static bool odd_countdown(uint64_t n);
};
