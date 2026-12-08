#include <itree_argument_performed_early.h>

#include <cassert>
#include "probe_itree_argument_performed_early.h"

int main() {
  using M = ItreeArgumentPerformedEarly;
  M::prog(false);
  assert(probe_count == 0);
  M::prog(true);
  assert(probe_count == 1);
  M::prog_rep(Nat::s(Nat::s(Nat::o())));
  assert(probe_count == 3);
  return 0;
}
