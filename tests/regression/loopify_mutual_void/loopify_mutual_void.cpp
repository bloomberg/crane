#include "loopify_mutual_void.h"

void LoopifyMutualVoid::even_void(uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    uint64_t m = n - 1;
    if (m == 0) {
      return;
    }
    uint64_t m0 = m - 1;
    n = m0;
  }
}

void LoopifyMutualVoid::odd_void(uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    uint64_t m = n - 1;
    if (m == 0) {
      return;
    }
    uint64_t m0 = m - 1;
    n = m0;
  }
}
