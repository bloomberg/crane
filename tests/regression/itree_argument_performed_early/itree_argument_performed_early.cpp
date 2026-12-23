#include "itree_argument_performed_early.h"

void ItreeArgumentPerformedEarly::prog(bool b) {
  when(b, []() {
    probe_with(Nat::s(Nat::o()));
    return std::monostate{};
  });
}

void ItreeArgumentPerformedEarly::prog_rep(const Nat &n) {
  rep(n, []() {
    probe();
    return std::monostate{};
  });
}
