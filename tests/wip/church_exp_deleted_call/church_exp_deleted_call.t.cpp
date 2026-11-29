// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <church_exp_deleted_call.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  assert(ChurchExpDeletedCall::t_1 == UINT64_C(8));
  std::cout << "church_exp_deleted_call: PASSED" << std::endl;
  return 0;
}
