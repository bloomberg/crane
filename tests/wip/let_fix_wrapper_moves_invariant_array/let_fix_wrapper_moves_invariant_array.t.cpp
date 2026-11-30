// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include "let_fix_wrapper_moves_invariant_array.h"

#include <iostream>

int main() {
  // What vm_compute gives the program.
  if (LetFixWrapperMovesInvariantArray::t_1 != 4) {
    std::cout << "let_fix_wrapper_moves_invariant_array: wrong result" << std::endl;
    return 1;
  }
  std::cout << "All let_fix_wrapper_moves_invariant_array tests passed!" << std::endl;
  return 0;
}
