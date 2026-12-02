#include "loopify_nested_local_fix.h"

uint64_t LoopifyNestedLocalFix::count(const List<uint64_t> &ns) {
  uint64_t acc = 0;
  // Tail recursion as a loop.
  uint64_t cur_acc = acc;
  const List<uint64_t> *cur_ms = &ns;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_ms->v())) {
      return cur_acc;
    } else {
      const auto &[m, rest] = std::get<List<uint64_t>::Cons>(cur_ms->v());
      auto inner = [&](uint64_t a) -> uint64_t {
        // Tail recursion as a loop.
        uint64_t cur_k = m;
        while (cur_k != 0) {
          ++a;
          --cur_k;
        }
        return a;
      };
      cur_acc = inner(cur_acc);
      cur_ms = rest.get();
    }
  }
}
