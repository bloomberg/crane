// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <rank2_tagged_abbreviation_param.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  assert(Rank2TaggedAbbreviationParam::t_1 == UINT64_C(7));
  std::cout << "rank2_tagged_abbreviation_param: PASSED" << std::endl;
  return 0;
}
