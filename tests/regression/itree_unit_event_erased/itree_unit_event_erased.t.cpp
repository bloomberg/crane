#include <itree_unit_event_erased.h>

#include <cassert>
#include "probe_itree_unit_event_erased.h"

int main() {
  using M = ItreeUnitEventErased;
  M::tick();
  assert(probe_count == 1);
  M::ask();
  assert(probe_count == 2);
  return 0;
}
