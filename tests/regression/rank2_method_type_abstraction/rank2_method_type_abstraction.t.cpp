// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <rank2_method_type_abstraction.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  assert(Rank2MethodTypeAbstraction::t_1 == UINT64_C(3));
  std::cout << "rank2_method_type_abstraction: PASSED" << std::endl;
  return 0;
}
