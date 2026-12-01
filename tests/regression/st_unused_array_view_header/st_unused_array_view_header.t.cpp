// Regression (Ephyra round 37): the header must include <span> for g1's
// array view parameter without the driver including it first.
#include <st_unused_array_view_header.h>

#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
  uint64_t p = 41;
  std::vector<uint64_t> q{1, 2, 3};
  assert(StUnusedArrayViewHeader::g1(&p, q, 1) == 42);
  std::cout << "st_unused_array_view_header: ok" << std::endl;
  return 0;
}
