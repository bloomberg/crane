#include "ascii_match_local_fix_capture.h"

bool AsciiMatchLocalFixCapture::f(const Ascii &, const List<uint64_t> &m) {
  return m.forallb([=, e = e](uint64_t) {
    auto go = [&](const List<uint64_t> &l, bool) -> bool {
      const List<uint64_t> *cur_l = &l;
      while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
        const auto &[_, r] = *c;
        cur_l = r.get();
      }
      return true;
    };
    return go(List<uint64_t>::cons(0, List<uint64_t>::nil()), true);
  });
}
