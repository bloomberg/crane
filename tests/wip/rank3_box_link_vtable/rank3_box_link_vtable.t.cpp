// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <rank3_box_link_vtable.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  assert(Rank3BoxLinkVtable::t_1 == UINT64_C(2431));
  std::cout << "rank3_box_link_vtable: PASSED" << std::endl;
  return 0;
}
