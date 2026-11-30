#pragma once
/// @file
/// Found by Ephyra (round 20). `Crane Bake` of a constant whose body is a
/// bare primitive string literal (<tt>Mapping\.Std</tt>: `std::string`). A
/// variant
/// the round-19 fixes (`bake_prim_string`, `string_literal_as_char_pointer`)
/// did not cover: those baked a `cat` and a list of literals.
///
/// Expected: baked; `word = "abc"`, `word_ok = true`.
///
/// Fixed: the bake driver did not compile ("crane::bake: no way to write a
/// value of this type"): the bake unit declared
/// `crane::bake::root("abc")`, whose template parameter was deduced from
/// the literal as `const char*`.  The root is now handed over at the
/// constant's declared type, <tt>crane::bake::template
/// root\<std::string\>(\.\.\.)</tt>,
/// whatever the initialiser deduces to.

#include <cstdint>
#include <string>
#include <string_view>

#include "crane_bake.h"
extern const crane::bake::image crane_baked_word_7b0191877a0d;

struct BakeStringLiteral {
  static inline const std::string word =
      crane::bake::read<std::string>(crane_baked_word_7b0191877a0d);
  static inline const bool word_ok =
      static_cast<int64_t>(std::string_view{word}.size()) == INT64_C(3);
};
