// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <doxygen_docs.h>

#include <fstream>
#include <iostream>
#include <string>

// ============================================================================
//                     STANDARD BDE ASSERT TEST FUNCTION
// ----------------------------------------------------------------------------

namespace {

int testStatus = 0;

void aSsErT(bool condition, const char *message, int line) {
  if (condition) {
    std::cout << "Error " __FILE__ "(" << line << "): " << message
              << "    (failed)" << std::endl;

    if (0 <= testStatus && testStatus <= 100) {
      ++testStatus;
    }
  }
}

} // namespace

#define ASSERT(X)                                                              \
  {                                                                            \
    aSsErT(!(X), #X, __LINE__);                                                \
  }

// ============================================================================
//                              MAIN PROGRAM
// ----------------------------------------------------------------------------

// Check that a file contains a given substring
bool file_contains(const std::string &path, const std::string &needle) {
  std::ifstream f(path);
  if (!f.is_open())
    return false;
  std::string contents((std::istreambuf_iterator<char>(f)),
                       std::istreambuf_iterator<char>());
  return contents.find(needle) != std::string::npos;
}

int main() {
  const std::string header = "doxygen_docs.h";

  // The file's opening comment is the header's @file block, its heading a
  // Markdown heading
  ASSERT(file_contains(header, "#pragma once\n/// @file\n/// Rocqdoc comments "
                               "become Doxygen comments"));
  ASSERT(file_contains(header, "/// ## Markup"));

  // Constructors, fields, emphasis
  ASSERT(file_contains(header, "/// A shape: *either* of two alternatives."));
  ASSERT(file_contains(header,
                       "/// A circle of the given radius.\n    struct Circle"));
  ASSERT(file_contains(header,
                       "/// Its horizontal coordinate.\n    uint64_t px;"));

  // References, a list and a code block
  ASSERT(file_contains(header, "/// The area of @p s, a `DoxygenDocs::shape`:"));
  ASSERT(file_contains(header, "/// - a `Rect` multiplies its sides."));
  ASSERT(file_contains(header,
                       "/// @code\n  /// area (Rect 2 3) = 6\n  /// @endcode"));
  ASSERT(file_contains(header, "/// `twice f x` applies @p f to @p x twice"));
  // the callable's type is named after its parameter, so no @tparam line
  ASSERT(file_contains(header, "static A twice(F &&f, const A &x)"));
  ASSERT(!file_contains(header, "@tparam F"));

  // A class, its instance's dictionary parameter, a module type
  ASSERT(file_contains(header, "/// Things that have a size.\ntemplate"));
  // the dictionary parameter is named after its class, so no @tparam line
  ASSERT(file_contains(header, "template <typename SizedI, typename A>\n    requires Sized<SizedI, A>"));
  ASSERT(!file_contains(header, "@tparam SizedI"));
  ASSERT(file_contains(header, "/// Something that can be scaled.\ntemplate"));

  // One name in two modules: each keeps its own comment
  ASSERT(file_contains(header, "/// Halves @p n.\n    static uint64_t scale"));
  ASSERT(file_contains(header, "/// Doubles @p n.\n    static uint64_t scale"));
  ASSERT(file_contains(header,
                       "/// The larger of the two scales.\n  struct Large"));

  // Text that would read as a command is escaped
  ASSERT(file_contains(header, "a backslash \\\\ and"));
  ASSERT(file_contains(header, "at \\@ sign"));

  // The implementation file repeats no comment
  ASSERT(!file_contains("doxygen_docs.cpp", "///"));

  // The program
  using D = DoxygenDocs;
  ASSERT(D::area(D::shape::rect(2, 3)) == 6);
  ASSERT(D::area(D::shape::circle(2)) == 12);
  ASSERT(D::twice([](uint64_t n) { return n + 1; }, uint64_t{5}) == 7);
  ASSERT(D::Small::scale(8) == 4);
  ASSERT(D::Large::scale(8) == 16);
  ASSERT(D::NatScalable::scale(3) == 6);

  return testStatus;
}
