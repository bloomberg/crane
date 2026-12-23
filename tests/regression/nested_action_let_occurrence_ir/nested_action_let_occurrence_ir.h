#pragma once
/// @file
/// An action named by a `let` that itself names an action by a `let` and uses
/// it (`t`), and a local function answering an action that binds another one in
/// its body (`t_fun`). The outer binding is lifted to a helper whose template
/// head names the type variables minted for it and for everything inside it,
/// the inner binding's included; the inner one is lowered under that head and
/// passes the IR check. `t` prints "bbbb" and answers 1, `t_fun` prints "4353"
/// and answers 3.

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <variant>

struct NestedActionLetOccurrenceIr {
  static void t_crane_a(const std::monostate) {
    crane::fn<void(std::monostate)> b = [](std::monostate) {
      std::cout << "b";
      return std::monostate{};
    };
    b(std::monostate{});
    b(std::monostate{});
  }

  static uint64_t t();
  static void show(uint64_t n);
  static uint64_t t_fun();
};
