#include "loopify_reread_loop_pointer.h"

bool LoopifyRereadLoopPointer::g(const LoopifyRereadLoopPointer::tree &t) {
  const LoopifyRereadLoopPointer::tree *cur_t = &t;
  while (const auto *n =
             std::get_if<LoopifyRereadLoopPointer::tree::Node>(&cur_t->v())) {
    const auto &[l, _, _] = *n;
    cur_t = l.get();
  }
  return pt{0, true}.py;
}
