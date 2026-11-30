#pragma once
/// @file
/// Regression test: a definition named `main` returning an erased monad
/// (sequential ITree mode) must generate a valid C++ entry point.
///
/// Previously, the wrapper unconditionally emitted `_main()->run()`,
/// but in sequential mode the monad is erased, so `_main()` returns a
/// plain type and `->run()` is invalid.

#include <iostream>
#include <string>
#include <string_view>
#include <variant>

struct MainEntrypoint {
  static void main();
};
