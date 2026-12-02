#include "loopify_option.h"

std::optional<uint64_t> LoopifyOption::lookup_opt(
    uint64_t key, const LoopifyOption::list<std::pair<uint64_t, uint64_t>> &l) {
  // Tail recursion as a loop.
  const LoopifyOption::list<std::pair<uint64_t, uint64_t>> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<
            LoopifyOption::list<std::pair<uint64_t, uint64_t>>::Nil>(cur_l->v())) {
      return std::optional<uint64_t>();
    } else {
      const auto &[p, xs] =
          std::get<LoopifyOption::list<std::pair<uint64_t, uint64_t>>::Cons>(
              cur_l->v());
      if (p.first == key) {
        return std::make_optional<uint64_t>(p.second);
      }
      cur_l = xs.get();
    }
  }
}
