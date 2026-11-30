#include "local_tail_loop_default.h"

/// A tail-recursive local fixpoint becomes a loop without Crane Loopify:
/// its call depth is bounded however long the input, and it is an ordinary
/// lambda rather than a self-applying one.
uint64_t LocalTailLoopDefault::sum_to(uint64_t n) {
  uint64_t _lc1_acc = 0;
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  uint64_t _lc1_loop_acc = _lc1_acc;
  while (true) {
    if (n <= 0) {
      return _lc1_loop_acc;
    }
    uint64_t k_ = n - 1;
    _lc1_loop_acc = _lc1_loop_acc + n;
    n = k_;
  }
}
