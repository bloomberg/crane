// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <rank2_meta_scope.h>

#include <cassert>
#include <iostream>

int main() {
  // [tl] of a three-element and of a two-element list.
  assert(Rank2MetaScope::t_1 == 3);
  std::cout << "rank2_meta_scope: PASSED" << std::endl;
  return 0;
}
