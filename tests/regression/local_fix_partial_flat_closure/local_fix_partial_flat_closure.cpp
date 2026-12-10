#include "local_fix_partial_flat_closure.h"

bool LocalFixPartialFlatClosure::t(const List<uint64_t> &l) {
  return l.existsb(twice<crane::fn<bool(uint64_t)>>(
      [&]() {
        auto go = [=](List<std::string> k,
                      crane::fn<bool(crane::fn<bool(uint64_t)>, uint64_t)> acc,
                      crane::fn<bool(uint64_t)> x, uint64_t x0) -> bool {
          List<std::string> cur_k = std::move(k);
          while (auto *c =
                     std::get_if<List<std::string>::Cons>(&cur_k.v_mut())) {
            const auto &[_, r] = *c;
            cur_k = List<std::string>(*r);
          }
          return acc(std::move(x), x0);
        };
        return [=](crane::fn<bool(uint64_t)> _pa0) {
          return [=](uint64_t _pa1) {
            return go(
                List<std::string>::cons("", List<std::string>::nil()),
                [](crane::fn<bool(uint64_t)>, uint64_t) { return true; },
                _pa0,
                _pa1);
          };
        };
      }(),
      [](uint64_t) { return true; }));
}
