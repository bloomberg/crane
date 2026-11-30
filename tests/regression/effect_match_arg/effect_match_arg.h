#pragma once
/// @file
/// Test: match/conditional expressions as arguments to effect functions.
/// When `set_env key value` is called and `value` is a match expression,
/// the C++ ternary <tt>flag \? "yes"s : "no"s</tt> is substituted for `%a1` in
/// <tt>setenv(\%a0\.c_str(), \%a1\.c_str(), 1)</tt>. The <tt>\.c_str()</tt>
/// binds to
/// `"no"s` only (member access has highest precedence), producing
/// <tt>flag \? "yes"s : "no"s\.c_str()</tt> where the ternary resolves to
/// `std::string` but `setenv` expects `const char*`.

#include <cstdlib>
#include <iostream>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <variant>

struct EffectMatchArg {
  /// 1. Bool match as value argument to set_env
  static void set_bool_value(bool flag, const std::string &key);
  /// 2. Bool match as key argument to set_env
  static void set_bool_key(bool flag, const std::string &value);
  /// 3. Option match result as argument to set_env
  static void set_option_value(const std::string &key,
                               const std::optional<std::string> &r);
  /// 4. Bool match as argument to print_endline — exercises \<\< precedence
  static void print_conditional(bool flag);
  /// 5. Bool match as argument to get_env
  static std::optional<std::string> get_conditional(bool flag);
  /// 6. Chained: match result passed to set_env then get_env
  static std::optional<std::string> round_trip_match(bool flag);
};
