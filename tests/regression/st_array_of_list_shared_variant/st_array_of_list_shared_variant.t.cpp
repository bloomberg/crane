// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include "st_array_of_list_shared_variant.h"

#include <iostream>

int main() {
  using L = List<uint64_t>;
  uint64_t s = STArrayOfListSharedVariant::sum_of(
                   L::cons(1, L::cons(2, L::cons(3, L::nil()))))
                   .first;
  int status = 0;
  if (s != 4) {
    std::cout << "Error: sum " << s << " (expected 4)" << std::endl;
    status = 1;
  }
  if (status == 0) {
    std::cout << "All st_array_of_list_shared_variant tests passed!"
              << std::endl;
  }
  return status;
}
