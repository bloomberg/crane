#include "itree_argument_performed_early.h"

void ItreeArgumentPerformedEarly::prog(bool b) {
  when(b, [](std::monostate) { return probe_with(Nat::s(Nat::o())); });
}

void ItreeArgumentPerformedEarly::prog_rep(const Nat &n) {
  rep(n, [](std::monostate) { return probe(); });
}
