#include "id_let_pair_partial_static_proj.h"

uint64_t IdLetPairPartialStaticProj::plain(uint64_t o, uint64_t) { return o; }

uint64_t IdLetPairPartialStaticProj::act(std::pair<uint64_t, uint64_t> a,
                                         uint64_t x) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto id_1 = crane::immortal(Datatypes::id<
      crane::fn<uint64_t(std::pair<uint64_t, uint64_t>, uint64_t)>>(
      [](std::pair<uint64_t, uint64_t> i, uint64_t x0) {
        const auto &[a0, b] = i;
        return plain(a0 + b, x0);
      }));
  return id_1(a, x);
}
