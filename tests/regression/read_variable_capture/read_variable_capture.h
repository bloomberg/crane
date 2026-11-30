#pragma once
/// @file
/// Bug: `read`'s inline custom uses `[]()`  (no-capture lambda) instead of
/// `[&]()`.  When called with a variable argument (not a literal), the
/// generated C++ lambda references an outer variable without capturing it,
/// producing a compilation error.
///
/// Contrast with `write_file`, which correctly uses `[&]()`.

#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>
#include <string_view>
#include <system_error>

struct ReadVariableCapture {
  /// Works: literal argument — no capture needed
  static std::string read_literal();
  /// Bug: variable argument — @p path not captured by <tt>[]() { \.\.\. path
  /// \.\.\. }()</tt>
  static std::string read_variable(const std::string &path);
  /// Bug: same issue with `file_exists` which is
  /// <tt>std::filesystem::exists(\.\.\.)</tt>,
  /// but that's a plain expression, not a lambda, so it works.
  /// This test is for `read` specifically.
  static std::string read_and_check(const std::string &path);
};
