#include "loopify_nested_local_fix.h"

uint64_t LoopifyNestedLocalFix::count(const List<uint64_t> &ns) {
  uint64_t acc = 0;
  uint64_t cur_acc = acc;
  const List<uint64_t> *cur_ms = &ns;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_ms->v())) {
    const auto &[m, rest] = *c;
    auto inner = [&](uint64_t a) -> uint64_t {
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
  return cur_acc;
}
