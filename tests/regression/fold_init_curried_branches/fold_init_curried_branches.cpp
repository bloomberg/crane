#include "fold_init_curried_branches.h"

uint64_t FoldInitCurriedBranches::pick(uint64_t n) {
  crane::fn<int64_t(uint64_t, bool)> w = [=](uint64_t, bool) {
    if (n == 0) {
      return INT64_C(5);
    }
    return INT64_C(7);
  };
  auto value = w(UINT64_C(0), true);
  return static_cast<uint64_t>(value < 0 ? 0 : value);
}
