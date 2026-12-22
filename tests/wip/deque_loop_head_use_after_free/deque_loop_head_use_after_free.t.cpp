#include <deque_loop_head_use_after_free.h>

#include <cassert>

int main() {
  assert(DequeLoopHeadUseAfterFree::t_digits == 1234u);
  assert(DequeLoopHeadUseAfterFree::t_pairs == 123456u);
  assert(DequeLoopHeadUseAfterFree::t_join == 1u);
  return 0;
}
