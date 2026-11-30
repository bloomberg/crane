#include "loopify_shadow_update_reads_binding.h"

uint64_t LoopifyShadowUpdateReadsBinding::apply_n(
    uint64_t n, uint64_t v, const List<crane::fn<uint64_t(uint64_t)>> &fs) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  List<crane::fn<uint64_t(uint64_t)>> _loop_fs = fs;
  while (true) {
    if (n <= 0) {
      return v;
    }
    uint64_t m = n - 1;
    if (std::holds_alternative<
            typename List<crane::fn<uint64_t(uint64_t)>>::Nil>(_loop_fs.v())) {
      _loop_fs = List<crane::fn<uint64_t(uint64_t)>>::nil();
      n = m;
    } else {
      const auto &[a0, a1] =
          std::get<typename List<crane::fn<uint64_t(uint64_t)>>::Cons>(
              _loop_fs.v());
      List<crane::fn<uint64_t(uint64_t)>> _next_fs(*a1);
      v = a0(v);
      n = m;
      _loop_fs = std::move(_next_fs);
    }
  }
}
