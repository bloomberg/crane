#include "loopify_mutual_countdown.h"

bool LoopifyMutualCountdown::even_countdown(uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    uint64_t n_ = n - 1;
    if (n_ == 0) {
      return false;
    }
    uint64_t n_0 = n_ - 1;
    n = n_0;
  }
  return true;
}

bool LoopifyMutualCountdown::odd_countdown(uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    uint64_t n_ = n - 1;
    if (n_ == 0) {
      return true;
    }
    uint64_t n_0 = n_ - 1;
    n = n_0;
  }
  return false;
}
