// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <record_rank2_field_poly_ctor.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  assert(RecordRank2FieldPolyCtor::t_1 == UINT64_C(2));
  assert(RecordRank2FieldPolyCtor::t_2 == UINT64_C(9));
  std::cout << "record_rank2_field_poly_ctor: PASSED" << std::endl;
  return 0;
}
