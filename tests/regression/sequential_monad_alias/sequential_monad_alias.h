#pragma once
/// @file

#include <iostream>
#include <type_traits>

struct SequentialMonadAlias {
  template <typename R> using IOt = R;
  static void aliased();
  static void direct();
  static void both();

  template <typename F>
    requires std::is_invocable_r_v<void, F &>
  static void twice(F &&m) {
    m();
    m();
  }
};
