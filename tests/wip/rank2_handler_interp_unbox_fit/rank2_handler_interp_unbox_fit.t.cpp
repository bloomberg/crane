// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <rank2_handler_interp_unbox_fit.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  assert(Rank2HandlerInterpUnboxFit::t_1 == UINT64_C(6));
  std::cout << "rank2_handler_interp_unbox_fit: PASSED" << std::endl;
  return 0;
}
