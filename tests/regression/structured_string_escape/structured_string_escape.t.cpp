// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <structured_string_escape.h>

#include <iostream>
#include <string>

int main() {
  int failures = 0;
  std::string lit = StructuredStringEscape::marked_literal;
  if (lit != "\xc3\xa9x") {
    std::cout << "marked_literal: " << lit.size() << " bytes\n";
    ++failures;
  }
  std::string computed = StructuredStringEscape::marked("y");
  if (computed != "\xc3\xa9yy") {
    std::cout << "marked: " << computed.size() << " bytes\n";
    ++failures;
  }
  if (failures == 0) std::cout << "ok\n";
  return failures;
}
