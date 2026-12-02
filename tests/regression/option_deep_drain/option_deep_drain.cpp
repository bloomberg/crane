#include "option_deep_drain.h"

OptionDeepDrain::chain OptionDeepDrain::build(uint64_t n,
                                              OptionDeepDrain::chain acc) {
  // Tail recursion as a loop.
  OptionDeepDrain::chain cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t m = n - 1;
    cur_acc = chain::link(
        n, std::make_optional<OptionDeepDrain::chain>(std::move(cur_acc)));
    n = m;
  }
  return cur_acc;
}

uint64_t OptionDeepDrain::go(uint64_t n) {
  auto &&_sv = build(
      n, chain::link(UINT64_C(0), std::optional<OptionDeepDrain::chain>()));
  const auto &[x, _] = std::get<OptionDeepDrain::chain::Link>(_sv.v());
  return x;
}
