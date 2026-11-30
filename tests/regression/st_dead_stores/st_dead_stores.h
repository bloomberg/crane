#pragma once
/// @file
/// References that are only ever written.  Scalar replacement keeps a
/// reference used only where it is created in a local, and a store into it
/// nothing reads is dropped with it; what is left must not be a variable
/// only ever set, which `-Wunused-but-set-variable` rejects:
/// - written_only: a reference a loop helper writes and nothing reads;
/// - read_by_dead_store: a loop parameter read only to initialise a
/// reference nothing reads -- the parameter is then only ever assigned;
/// - written_in_branch: a reference written in one branch of a
/// conditional, read in neither;
/// - written_in_unused_branch: the same where nothing reads the
/// conditional's value either: what computes it still runs, without
/// the store.

#include <crane_itree.h>
#include <cstdint>
#include <string>
#include <string_view>
#include <variant>

enum class Refs;
/// The types a program sees: references and arrays holding values of a
/// type.
enum class Refs { BUILD_REFS };
/// A loop helper writes `r` three times; nothing reads it.
uint64_t written_only();
/// The loop parameter `acc` only initialises a reference nothing reads.
uint64_t read_by_dead_store();
/// `r` is written in one branch and read in neither.
uint64_t written_in_branch(bool b);
/// As written_in_branch, with the branch's value unused but its update of `s`
/// kept.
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
