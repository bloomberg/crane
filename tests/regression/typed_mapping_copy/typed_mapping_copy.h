#pragma once
/// @file
/// A typed mapping's copy and access models decide how a parameter that
/// is only read is passed, with no list of C++ type names involved:
///
/// - Flag, mapped to `bool` with `BitCopy` and `ReadByValue`: by value.
/// - `Bag A`, mapped to `std::vector<%stored(element)>` with
/// `DuplicateValue` and `ReadByConstReference`: by `const&`.
/// - `Cell A`, mapped to `std::array<%stored(element), 1>` with
/// `CopyComponents ["element"]` and `ReadByComponents ["element"]`: by
/// value at `Cell Flag`, by `const&` at `Cell (Bag nat)`.
///
/// The program also uses `option`, mapped by the typed mapping of
/// <tt>Mapping\.Std</tt>.

#include <array>
#include <cstdint>
#include <memory>
#include <optional>
#include <vector>

struct TypedMappingCopy {
  static bool flag_both(bool a, bool b);
  static uint64_t bag_count(const std::vector<uint64_t> &b);
  static bool cell_flag(std::array<bool, 1> c);
  static uint64_t cell_bag_count(const std::array<std::vector<uint64_t>, 1> &c);
  static std::array<std::vector<uint64_t>, 1> make_cell(uint64_t n);
  static bool flag_of_option(std::optional<bool> o);
  static std::vector<uint64_t> bag_of_option(std::optional<uint64_t> o);
};
