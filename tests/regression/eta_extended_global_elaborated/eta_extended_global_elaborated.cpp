#include "eta_extended_global_elaborated.h"

uint64_t EtaExtendedGlobalElaborated::count_odds(const List<uint64_t> &l) {
  return both(l, [](List<uint64_t>,
                    const List<uint64_t> &eta0_) { return eta0_.length(); });
}

uint64_t EtaExtendedGlobalElaborated::count_evens(const List<uint64_t> &l) {
  return both(
      l,
      [](const List<uint64_t> &yes, List<uint64_t>) { return yes.length(); });
}

bool Nat::even(uint64_t n) {
  if (n <= 0) {
    return true;
  }
  uint64_t n0 = n - 1;
  if (n0 <= 0) {
    return false;
  }
  uint64_t n_ = n0 - 1;
  return Nat::even(n_);
}

bool Nat::odd(uint64_t n) { return !(Nat::even(n)); }
