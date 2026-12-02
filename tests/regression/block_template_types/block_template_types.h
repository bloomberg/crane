#pragma once
/// @file
/// Regression test for block template (\%result) type inference.
///
/// Verifies that \%result expansion emits the correct C++ type declaration for
/// non-string return types: unsigned int (nat), bool, and mixed.

#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>

struct BlockTemplateTypes {
  /// \%result inferred as `unsigned int`.
  static uint64_t test_read_nat();
  /// \%result inferred as `bool`, with `unsigned int` in same scope.
  static std::string test_is_positive();
  /// \%result inferred as `unsigned int` from `string` argument. Tests result
  /// together with nat return type.
  static uint64_t test_parse_nat();
  /// Three different block template types in one function: `std::string`
  /// (get_line), `unsigned int` (read_nat), `bool` (is_positive).
  static std::string test_mixed();
  /// Two `unsigned int` block templates with arithmetic on results.
  static uint64_t test_nat_arith();
};
