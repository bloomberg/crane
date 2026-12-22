#pragma once
/// @file
/// Test: Effect composition using the real InteractionTrees library.
///
/// Demonstrates multiple effect types defined as inductives, composed with
/// `+'`, and lifted via `embed`.

#include "fn.h"
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>

/// ------------------------------------------------------------------
struct ITreeEffects {
  static void greet();
  static uint64_t roll_dice(uint64_t sides);
  static void timed_greeting();
  static void echo_loop(uint64_t n);
};
