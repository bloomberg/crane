#pragma once

#include <crane_itree.h>
#include <cstdint>
#include <string>
#include <string_view>
#include <variant>

enum class Refs;
enum class Refs { BUILD_REFS };
/// written_only, run in C++.
uint64_t written_only();
/// read_by_dead_store, run in C++.
uint64_t read_by_dead_store();
/// written_in_branch, run in C++.
uint64_t written_in_branch(bool b);
/// written_in_unused_branch, run in C++.
uint64_t written_in_unused_branch(bool b);

struct STDeadStores {
  /// written_only, run in C++.
  static inline const uint64_t written_only = ::written_only();
  /// read_by_dead_store, run in C++.
  static inline const uint64_t read_by_dead_store = ::read_by_dead_store();
  /// written_in_branch, run in C++.
  static uint64_t written_in_branch(bool b);
  /// written_in_unused_branch, run in C++.
  static uint64_t written_in_unused_branch(bool b);
};
