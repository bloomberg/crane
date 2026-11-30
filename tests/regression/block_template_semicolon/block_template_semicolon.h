#pragma once
/// @file
/// Test: Block template (\%result) with semicolons in string arguments.
///
/// The Sblock_custom rendering in cpp_print.ml splits the rendered body
/// on ';' to produce separate statements. If a string argument passed to
/// the template contains a semicolon, the split could break the string
/// literal across multiple "statements."
///
/// Example: read_trimmed "a;b" should produce:
/// { std::ifstream _f("a;b"s); std::getline(_f, s); }
/// NOT:
/// { std::ifstream _f("a;
/// b"s);
/// std::getline(_f, s);
/// };

#include <fstream>
#include <string>
#include <string_view>

struct BlockTemplateSemicolon {
  /// String argument with semicolons in expression position (monad right
  /// identity)
  /// Tests gen_block_iife semicolon splitting
  static std::string read_semicolon_expr();
  /// String argument with semicolons in statement position (bind with
  /// computation)
  /// Tests Sblock_custom semicolon splitting
  static std::string read_semicolon_stmt();
  /// String argument with no semicolons (control case)
  static std::string read_normal();
};
