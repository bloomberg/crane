// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <rank2_promoted_field_slot.h>

#include <cassert>
#include <iostream>

int main() {
  // The handler reads the ticks, then touches the state once.
  assert(Rank2PromotedFieldSlot::read_ticks == 3);
  assert(Rank2PromotedFieldSlot::touched_ticks == 4);
  std::cout << "rank2_promoted_field_slot: PASSED" << std::endl;
  return 0;
}
