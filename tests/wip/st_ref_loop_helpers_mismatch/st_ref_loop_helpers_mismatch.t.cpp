// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include "st_ref_loop_helpers_mismatch.h"

#include <iostream>

int main() {
  // vm_compute says 58.
  if (STRefLoopHelpersMismatch::t_1 != 58) {
    std::cout << "Error: t_1 = " << STRefLoopHelpersMismatch::t_1
              << " (expected 58)" << std::endl;
    return 1;
  }
  std::cout << "All st_ref_loop_helpers_mismatch tests passed!" << std::endl;
  return 0;
}
