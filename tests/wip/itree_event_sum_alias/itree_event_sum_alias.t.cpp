#include <itree_event_sum_alias.h>

#include <cassert>

int main() {
  using M = ItreeEventSumAlias;
  assert(M::m == 1);
  return 0;
}
