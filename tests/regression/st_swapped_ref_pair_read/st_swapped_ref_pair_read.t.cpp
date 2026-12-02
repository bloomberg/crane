// Regression: a pair read through a swapped reference in a loop helper.
#include <st_swapped_ref_pair_read.h>

#include <cassert>
#include <iostream>

int main() {
  assert(STSwappedRefPairRead::t == 19);
  std::cout << "st_swapped_ref_pair_read: ok" << std::endl;
  return 0;
}
