#pragma once
/// @file
/// Workflow test: combines multiple effect types in complex patterns.
/// Exercises: block templates, option matching, bool matching,
/// effects inside match arms, recursive monadic functions,
/// and functions returning complex types from effects.

#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fcntl.h>
#include <filesystem>
#include <iostream>
#include <memory>
#include <optional>
#include <random>
#include <stdexcept>
#include <string>
#include <string_view>
#include <sys/stat.h>
#include <system_error>
#include <unistd.h>
#include <utility>
#include <variant>

struct EffectWorkflow {
  /// 1. Use 5 different effect types in one function
  static std::string full_workflow(const std::string &prefix);
  /// 2. Match on bool from create_directory inside a chain
  static std::string conditional_create(const std::string &path);
  /// 3. get_line (block template) followed by env set using the result
  static void read_and_set();
  /// 4. Recursive function using effects
  static uint64_t repeat_log(uint64_t n, const std::string &msg);
  /// 5. Effect returning option, matched, then another effect
  static std::string env_or_create(const std::string &name,
                                   const std::string &path);
  /// 6. Pure let after block template
  static int64_t read_length();
  /// 7. Multiple block templates of different types
  static std::pair<std::string, std::string> double_read();
  /// 8. Return int literal in monadic context
  static int64_t return_literal();
};
