#include "local_tail_loop_default.h"

uint64_t LocalTailLoopDefault::sum_to(uint64_t n) {
  uint64_t acc = 0;
  // Tail recursion as a loop.
  uint64_t cur_acc = acc;
  while (n != 0) {
    uint64_t k_ = n - 1;
    cur_acc = cur_acc + n;
    n = k_;
  }
  return cur_acc;
}
