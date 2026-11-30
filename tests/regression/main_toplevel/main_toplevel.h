#pragma once
/// @file
/// Regression test: a top-level main definition (outside any module)
/// must be renamed to `_main` to avoid colliding with the generated
/// `int main()` wrapper.
///
/// This mirrors the pattern used in real applications where a module
/// holds the logic and a top-level main ties it together.

#include <iostream>
#include <string>
#include <string_view>
#include <variant>

struct Greeter {
  static void greet();
};

int main();
