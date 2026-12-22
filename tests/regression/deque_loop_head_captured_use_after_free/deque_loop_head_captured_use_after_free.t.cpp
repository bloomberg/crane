#include <deque_loop_head_captured_use_after_free.h>

#include <cassert>

int main() {
  assert(DequeLoopHeadCapturedUseAfterFree::t_fun == 139u);
  assert(DequeLoopHeadCapturedUseAfterFree::t_list == 223u);
  assert(DequeLoopHeadCapturedUseAfterFree::t_pair == 13u);
  assert(DequeLoopHeadCapturedUseAfterFree::t_if == 1200u);
  assert(DequeLoopHeadCapturedUseAfterFree::t_let == 1040403u);
  return 0;
}
