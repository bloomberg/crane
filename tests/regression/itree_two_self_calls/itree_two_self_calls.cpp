#include "itree_two_self_calls.h"

void ItreeTwoSelfCalls::walk(uint64_t fuel, uint64_t l, uint64_t r) {
  while (fuel != 0) {
    uint64_t f = fuel - 1;
    if (l < r) {
      uint64_t p = (l + r) / 2;
      walk(f, l, crane::saturating_sub(p, UINT64_C(1)));
      l = p + 1;
      fuel = f;
    } else {
      return;
    }
  }
}

void ItreeTwoSelfCalls::run(uint64_t n) { walk(n, 0, n); }
