#pragma once
/// @file
/// An action named by a `let` is performed where it is used, each time it is,
/// and not where it is named: twice in `twice`, never in `never`, whose action
/// is a parameter, and after another one in `after`. Expected: `twice` prints
/// "xx", `never` nothing, `after` "yx".

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <variant>

struct LetBoundActionPerformedOnce {
  static uint64_t twice();

  template <typename F> static uint64_t choose(F &&m, bool b) {
    if (b) {
      return m(std::monostate{});
    }
    return 0;
  }

  static uint64_t never();
  static uint64_t after();
};
