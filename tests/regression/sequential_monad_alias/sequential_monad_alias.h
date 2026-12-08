#pragma once
/// @file

#include <iostream>
#include <variant>

struct SequentialMonadAlias {
  static void aliased();
  static void direct();
  static void both();

  template <typename F> static void twice(F &&m) {
    m(std::monostate{});
    m(std::monostate{});
  }
};
