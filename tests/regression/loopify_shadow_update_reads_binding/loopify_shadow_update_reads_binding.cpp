#include "loopify_shadow_update_reads_binding.h"

uint64_t LoopifyShadowUpdateReadsBinding::apply_n(
    uint64_t n, uint64_t v, const List<crane::fn<uint64_t(uint64_t)>> &fs) {
  // Tail recursion as a loop.
  List<crane::fn<uint64_t(uint64_t)>> cur_fs = fs;
  while (n != 0) {
    uint64_t m = n - 1;
    if (std::holds_alternative<List<crane::fn<uint64_t(uint64_t)>>::Nil>(
            cur_fs.v())) {
      cur_fs = List<crane::fn<uint64_t(uint64_t)>>::nil();
      n = m;
    } else {
      const auto &[f, rest] =
          std::get<List<crane::fn<uint64_t(uint64_t)>>::Cons>(cur_fs.v());
      List<crane::fn<uint64_t(uint64_t)>> _next_fs(*rest);
      v = f(v);
      n = m;
      cur_fs = std::move(_next_fs);
    }
  }
  return v;
}
