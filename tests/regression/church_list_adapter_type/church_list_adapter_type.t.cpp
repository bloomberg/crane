// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <church_list_adapter_type.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  assert(ChurchListAdapterType::t_1 == UINT64_C(5));
  std::cout << "church_list_adapter_type: PASSED" << std::endl;
  return 0;
}
