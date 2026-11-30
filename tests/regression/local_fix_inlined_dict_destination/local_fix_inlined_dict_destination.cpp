#include "local_fix_inlined_dict_destination.h"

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
