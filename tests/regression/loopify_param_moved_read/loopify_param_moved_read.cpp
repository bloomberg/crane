#include "loopify_param_moved_read.h"

Sum<List<uint64_t>, String>
LoopifyParamMovedRead::g(const LoopifyParamMovedRead::tree &t, const String &) {
  const LoopifyParamMovedRead::tree *cur_t = &t;
  while (const auto *n =
             std::get_if<LoopifyParamMovedRead::tree::Node>(&cur_t->v())) {
    const auto &[_, _, r] = *n;
    cur_t = r.get();
  }
  return Sum<List<uint64_t>, String>::inr(String::emptystring());
}
