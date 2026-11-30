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

struct PingPong {
  /// Check if two strings are equal using PrimString.compare.
  static bool string_eq(std::string_view s1, std::string_view s2);
  /// The game loop.  Corecursive: each iteration prints "ping", reads a
  /// line, and either loops (if the user said "pong") or terminates.
  /// The final `Tau` is required by Rocq's productivity checker.
  static void run_game(uint64_t round);
  /// Entry point.
  static void play();
};
