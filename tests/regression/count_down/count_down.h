#pragma once
/// @file

#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

enum class Comparison;
enum class Comparison { EQ, LT, GT };

struct CountDown {
  /// Single effect then recurse: effect ;; recursive_call
  static void count_down(uint64_t n);
  /// Two effects then recurse: effect ;; effect ;; recursive_call
  static void two_prints(uint64_t n);
  /// Read from user, echo back, then recurse
  static void echo_loop(uint64_t n);
  /// Effect in base case too: both branches do IO
  static void announce(uint64_t n);
  /// Multiple arguments: two nat params, recurse on first
  static void repeat_msg(uint64_t n, const std::string &msg);
  static void run_fixpoint();
  /// Helper: compare two strings
  static bool string_eq(std::string_view s1, std::string_view s2);
  /// Coinductive: single effect then Tau-recurse, stop on "stop"
  static void co_count_down();
  /// Coinductive: two effects then Tau-recurse
  static void co_two_prints();
  /// Coinductive: read from user, echo back, then recurse
  static void co_echo_loop();
  /// Coinductive: effect in termination branch too
  static void co_announce(uint64_t round);
  /// Coinductive: multiple arguments, accumulator pattern
  static void co_repeat(const std::string &msg);
};
