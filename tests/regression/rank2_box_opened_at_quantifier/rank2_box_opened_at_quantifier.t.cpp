// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <rank2_box_opened_at_quantifier.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  assert(Rank2BoxOpenedAtQuantifier::t_1 == UINT64_C(2));
  assert(Rank2BoxOpenedAtQuantifier::t_2 == UINT64_C(32));
  assert(Rank2BoxOpenedAtQuantifier::t_3 == UINT64_C(118));
  std::cout << "rank2_box_opened_at_quantifier: PASSED" << std::endl;
  return 0;
}
