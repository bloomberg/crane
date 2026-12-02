#include "loopify_param_moved_read.h"

Sum<List<uint64_t>, String>
LoopifyParamMovedRead::g(const LoopifyParamMovedRead::tree &t, String s) {
  // Tail recursion as a loop.
  const LoopifyParamMovedRead::tree *cur_t = &t;
  while (true) {
    if (std::holds_alternative<LoopifyParamMovedRead::tree::Leaf>(cur_t->v())) {
      return Sum<List<uint64_t>, String>::inr(
          List<bool>::nil().template fold_left<String>(
              [=, s = std::move(s)](String, bool) { return s; },
              String::emptystring()));
    } else {
      const auto &[_, _, r] =
          std::get<LoopifyParamMovedRead::tree::Node>(cur_t->v());
      cur_t = r.get();
    }
  }
}
