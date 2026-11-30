#pragma once
/// @file
/// ST references: create, read, write and swap mutable cells holding
/// naturals or booleans. Proofs are in `STRefsProofs`.

#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

enum class Refs;
/// The types a program sees: references and arrays holding values of a
/// type.
enum class Refs { BUILD_REFS };
/// Two references read back their own initial values.
std::pair<uint64_t, uint64_t> new_and_read_both_nat();
/// A new reference reads back its initial value.
uint64_t tree_simp_nat();
/// A reference reads back its last write.
uint64_t tree_simp_another_nat();
/// swap from "Lazy Functional State Threads" (Launchbury and Peyton
/// Jones).
void swap(uint64_t *v, uint64_t *w);
/// swap on two fresh references, read back.
std::pair<uint64_t, uint64_t> swapped();
/// Two `bool` references read back their own initial values.
std::pair<bool, bool> new_and_read_both_bool();
/// A new `bool` reference reads back its initial value.
bool tree_simp_bool();

struct STRefs {
  /// new_and_read_both_nat, run in C++.
  static inline const std::pair<uint64_t, uint64_t> new_and_read_both_nat =
      ::new_and_read_both_nat();
  /// tree_simp_nat, run in C++.
  static inline const uint64_t tree_simp_nat = ::tree_simp_nat();
  /// tree_simp_another_nat, run in C++.
  static inline const uint64_t tree_simp_another_nat =
      ::tree_simp_another_nat();
  /// swapped, run in C++.
  static inline const std::pair<uint64_t, uint64_t> swapped = ::swapped();
  /// new_and_read_both_bool, run in C++.
  static inline const std::pair<bool, bool> new_and_read_both_bool =
      ::new_and_read_both_bool();
  /// tree_simp_bool, run in C++.
  static inline const bool tree_simp_bool = ::tree_simp_bool();
};
