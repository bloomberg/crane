#pragma once
/// @file

#include <iostream>
#include <variant>

struct SequentialMonadAlias {
  static void aliased();
  static void direct();
  static void both();
  static void twice(const std::monostate &m);
};
