#include "constructor_argument_match_local_fix.h"

ConstructorArgumentMatchLocalFix::d<crane::fn<uint64_t(uint64_t)>>
ConstructorArgumentMatchLocalFix::g(
    const ConstructorArgumentMatchLocalFix::e &x) {
  return d<crane::fn<uint64_t(uint64_t)>>::c(
      [&]() -> crane::fn<uint64_t(uint64_t)> {
        if (std::holds_alternative<ConstructorArgumentMatchLocalFix::e::E0>(
                x.v())) {
          return d<crane::fn<uint64_t(uint64_t)>>::n().hd(
              [](uint64_t x0) { return x0 + 1; });
        }
        auto go = [=](List<bool> l, crane::fn<uint64_t(uint64_t)> a,
                      uint64_t x0) -> uint64_t {
          List<bool> cur_l = std::move(l);
          while (auto *c = std::get_if<List<bool>::Cons>(&cur_l.v_mut())) {
            const auto &[_, r] = *c;
            cur_l = List<bool>(*r);
          }
          return a(x0);
        };
        return [=](uint64_t _pa0) {
          return go(
              List<bool>::cons(true, List<bool>::nil()),
              [](uint64_t x0) { return x0 + 1; },
              _pa0);
        };
      }(),
      d<crane::fn<uint64_t(uint64_t)>>::n());
}
