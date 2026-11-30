#pragma once
/// @file
/// Stress test for deep effect composition (3+ effects in one function).
/// Tests that ReSum infrastructure types are properly erased.

#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <variant>

struct EffectDeepCompose {
  /// 1. Function using all three effects
  static int64_t timed_env_op(const std::string &name,
                              const std::string &value);
  /// 2. Function using only console from inside bigE
  static void just_greet();
  /// 3. Function using env + console but not clock
  static void env_with_log(const std::string &name, const std::string &value);
  /// 4. Read env, print result
  static void show_env(const std::string &name);
  /// 5. Conditional clock read
  static int64_t maybe_time(bool measure);
  /// 6. Recursive function over all three effects
  static void repeat_n(uint64_t n);
};
