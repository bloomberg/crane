#pragma once
/// @file
/// An effectful operation inside an argument of a pure operation that ignores
/// that argument: the argument is evaluated for its effect and discarded. Where
/// the argument was a `let` (an immediately invoked lambda) or an `if`, the
/// effect was dropped with it: the test for an effect took a lambda called in
/// place as one not evaluated, and did not look inside statements.

#include <cstdint>
#include <probe_tick.h>

struct PureOpHiddenEffect {
  static int64_t let_arg(int64_t n);
  static int64_t match_arg(bool b, int64_t n);
  static int64_t direct_arg(int64_t n);
  /// The guarded remainder names the divisor twice when it is nonzero.
  static uint64_t repeated_divisor(uint64_t n, uint64_t d);
  /// Folding the literal zero-divisor branch discards the numerator's value.
  static uint64_t discarded_numerator(uint64_t n);
  static uint64_t branch_local(bool b, uint64_t n, uint64_t d);
};
