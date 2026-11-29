#pragma once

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
