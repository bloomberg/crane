// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <rank3_method_observer.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  assert(Rank3MethodObserver::t_2 == UINT64_C(6408));
  std::cout << "rank3_method_observer: PASSED" << std::endl;
  return 0;
}
