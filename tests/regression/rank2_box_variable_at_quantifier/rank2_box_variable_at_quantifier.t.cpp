// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <rank2_box_variable_at_quantifier.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  assert(Rank2BoxVariableAtQuantifier::t_direct == UINT64_C(3));
  assert(Rank2BoxVariableAtQuantifier::t_1 == UINT64_C(3));
  assert(Rank2BoxVariableAtQuantifier::t_2 == UINT64_C(45));
  std::cout << "rank2_box_variable_at_quantifier: PASSED" << std::endl;
  return 0;
}
