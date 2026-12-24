// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <interp_state_of_interp_reified.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  assert(InterpStateOfInterpReified::t_1 == UINT64_C(1526));
  std::cout << "interp_state_of_interp_reified: PASSED" << std::endl;
  return 0;
}
