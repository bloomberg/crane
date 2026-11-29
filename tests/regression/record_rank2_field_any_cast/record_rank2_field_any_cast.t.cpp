// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <record_rank2_field_any_cast.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  assert(RecordRank2FieldAnyCast::t_1 == UINT64_C(6));
  std::cout << "record_rank2_field_any_cast: PASSED" << std::endl;
  return 0;
}
