#include "loopify_mutual_void.h"

void LoopifyMutualVoid::even_void(uint64_t n) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  while (true) {
    if (n <= 0) {
      return;
    }
    uint64_t m = n - 1;
    if (m <= 0) {
      return;
    }
    uint64_t m0 = m - 1;
    n = m0;
  }
}

void LoopifyMutualVoid::odd_void(uint64_t n) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  while (true) {
    if (n <= 0) {
      return;
    }
    uint64_t m = n - 1;
    if (m <= 0) {
      return;
    }
    uint64_t m0 = m - 1;
    n = m0;
  }
}
