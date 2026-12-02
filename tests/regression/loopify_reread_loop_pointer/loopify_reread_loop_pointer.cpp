#include "loopify_reread_loop_pointer.h"

bool LoopifyRereadLoopPointer::g(const LoopifyRereadLoopPointer::tree &t) {
  // Tail recursion as a loop.
  const LoopifyRereadLoopPointer::tree *cur_t = &t;
  while (true) {
    if (std::holds_alternative<LoopifyRereadLoopPointer::tree::Leaf>(cur_t->v())) {
      return List<bool>::nil().template fold_left<LoopifyRereadLoopPointer::pt>(
          [](LoopifyRereadLoopPointer::pt acc, bool) { return acc; },
          pt{UINT64_C(0), true})
                 .py;
    } else {
      const auto &[l, _, _] =
          std::get<LoopifyRereadLoopPointer::tree::Node>(cur_t->v());
      cur_t = l.get();
    }
  }
}
