#include "st_bind_conditional_in_unit_action.h"

void STBindConditionalInUnitAction::v(bool *p, uint64_t i) {
  uint64_t z = [&]() -> uint64_t {
    if (i < 3) {
      *p = false;
      return i + 1;
    }
    bool b = *p;
    return b ? UINT64_C(4) : UINT64_C(5);
  }();
  *p = Nat::even(z);
}

bool Nat::even(uint64_t n) {
  if (n == 0) {
    return true;
  }
  uint64_t n0 = n - 1;
  if (n0 == 0) {
    return false;
  }
  uint64_t n_ = n0 - 1;
  return even(n_);
}
