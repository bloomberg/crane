#include "st_loop_result_in_unit_action.h"

void STLoopResultInUnitAction::v(const std::shared_ptr<bool> &p, uint64_t i) {
  auto h = [&](uint64_t k) -> uint64_t {
    uint64_t cur_acc = i;
    while (k != 0) {
      *p = Nat::even(cur_acc);
      cur_acc = 0;
      --k;
    }
    return 1 + cur_acc;
  };
  uint64_t y = h(UINT64_C(5));
  *p = Nat::even(y);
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
