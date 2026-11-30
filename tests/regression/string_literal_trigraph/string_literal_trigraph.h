#pragma once
/// @file
/// Found by Ephyra (round 19). A primitive string literal containing a
/// trigraph sequence (<tt>\?\?=</tt>, <tt>\?\?/</tt>, ...).
///
/// Expected: the generated C++ compiles with the test suite's flags and
/// `marks` is the three bytes <tt>\?\?=</tt>.
///
/// Fixed: the literal was printed as <tt>"\?\?="</tt> and clang rejected it:
/// "trigraph ignored `-Werror,-Wtrigraphs`".  The string literal printer
/// now escapes a <tt>\?</tt> that follows a <tt>\?</tt> (<tt>\?\\\?=</tt>).
/// Also on main.

#include <string>
#include <string_view>

struct StringLiteralTrigraph {
  static inline const std::string marks = "?\?=";
};
