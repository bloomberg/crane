#pragma once
/// @file
/// `Str.push` (`Utils.Strings`) of a string literal makes the literal the
/// `std::string` the character is appended to, (std::string("a") +
/// static_cast\<char\>(INT64_C(66))).substr(0, 16777211) rather than adding the
/// character to the literal's address; and a conditional between two literals
/// is pushed onto as a string. Found by hand while extending cranefuzz to
/// `Utils.Strings` (round 50). Expected: compiles; `t_lit = 1`, `t_if = 1`.

#include <cstdint>
#include <string>
#include <string_view>

struct StrPushLiteral {
  static inline const uint64_t t_lit =
      (std::string_view{(std::string("a") +
                         static_cast<char>(INT64_C(66)))
                            .substr(0, 16777211)} ==
       std::string_view{std::string_view("aB")} ? UINT64_C(1) : UINT64_C(0));
  static std::string f(bool b);
  static inline const uint64_t t_if =
      (std::string_view{f(false)} ==
       std::string_view{std::string_view("bB")} ? UINT64_C(1) : UINT64_C(0));
};
