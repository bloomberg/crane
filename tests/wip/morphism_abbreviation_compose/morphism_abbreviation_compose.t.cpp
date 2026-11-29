// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <morphism_abbreviation_compose.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  assert(MorphismAbbreviationCompose::t_1 == UINT64_C(14));
  assert(MorphismAbbreviationCompose::t_2 == UINT64_C(111));
  std::cout << "morphism_abbreviation_compose: PASSED" << std::endl;
  return 0;
}
