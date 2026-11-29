// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <boxed_partial_alias_arrow.h>

#include <iostream>

int main() {
  int failures = 0;
  if (BoxedPartialAliasArrow::r != 5) { std::cout << "r = " << BoxedPartialAliasArrow::r << "\n"; ++failures; }
  if (!BoxedPartialAliasArrow::f) { std::cout << "f\n"; ++failures; }
  if (BoxedPartialAliasArrow::partial(9) != 10) { std::cout << "partial\n"; ++failures; }
  if (BoxedPartialAliasArrow::partial_flag(3)) { std::cout << "partial_flag\n"; ++failures; }
  if (failures == 0) std::cout << "ok\n";
  return failures;
}
