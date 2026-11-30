#pragma once
/// @file
/// A structured operation body's string literal holding bytes outside
/// printable ASCII, used with a string literal argument and with a computed
/// one.  The string literal argument sent the call down the text path,
/// whose text escaped the body's literal with OCaml's <tt>String\.escaped</tt>:
/// decimal escapes, which C++ reads as octal, so `"é"` became six wrong
/// bytes.

#include <string>
#include <string_view>

struct StructuredStringEscape {
  static inline const std::string marked_literal =
      "\303\251" + std::string("x");
  static std::string marked(const std::string &s);
};
