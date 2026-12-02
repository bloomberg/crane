#pragma once
/// @file
/// Found by Ephyra (round 19). A primitive string literal containing a trigraph
/// sequence (`??=`, `??/`, ...).
///
/// Expected: the generated C++ compiles with the test suite's flags and `marks`
/// is the three bytes `??=`.
///
/// Fixed: the literal was printed as `"??="` and clang rejected it: "trigraph
/// ignored `-Werror,-Wtrigraphs`". The string literal printer now escapes a `?`
/// that follows a `?` (`?\?=`). Also on main.

#include <string>
#include <string_view>

struct StringLiteralTrigraph {
  static inline const std::string marks = "?\?=";
};
