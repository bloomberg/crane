#pragma once
/// @file
/// An action answering `unit` that is held by a variable, or is a parameter
/// (`t_param`), is passed to a polymorphic function next to one written in
/// place. All are `crane::fn<std::monostate()>`. Found by cranefuzz round 59
/// (FZ_EFFX). Expected: `t` prints "a" and answers 1, `t_param` prints "aa" and
/// answers 1.

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <utility>
#include <variant>

struct UnitActionVariablePolymorphicArgument {
  template <typename A> static A pick(bool c, A x, A y) {
    if (c) {
      return x;
    }
    return y;
  }

  static uint64_t t();

  template <typename A> static A id(A x) { return x; }

  template <typename F> static void twice(F &&m) {
    id<crane::fn<std::monostate()>>(m)();
    id<crane::fn<std::monostate()>>(m)();
  }

  static uint64_t t_param();
};
