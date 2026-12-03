#include "loopify_option.h"

std::optional<uint64_t> LoopifyOption::lookup_opt(
    uint64_t key, const LoopifyOption::list<std::pair<uint64_t, uint64_t>> &l) {
  const LoopifyOption::list<std::pair<uint64_t, uint64_t>> *cur_l = &l;
  while (
      const auto *c =
          std::get_if<LoopifyOption::list<std::pair<uint64_t, uint64_t>>::Cons>(
              &cur_l->v())) {
    const auto &[p, xs] = *c;
    if (p.first == key) {
      return std::make_optional<uint64_t>(p.second);
    }
    cur_l = xs.get();
  }
  return std::optional<uint64_t>();
}
