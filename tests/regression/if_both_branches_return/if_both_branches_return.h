#pragma once
/// @file
/// A `void` function whose body ends with a conditional both branches of
/// which only return.  Dropping the trailing `return;` of each branch left
/// `if (b) {}`; the conditional is its condition, evaluated only where it
/// may have an effect, and a branch left empty inside another is an early
/// exit.

#include <iostream>
#include <string>
#include <string_view>
#include <variant>

struct IfBothBranchesReturn {
  static void both_nothing(bool b);
  static void then_nothing(bool b);
  static void nested(bool b, bool c);
  static bool flip(bool b);
  static void on_call(bool b);
};
