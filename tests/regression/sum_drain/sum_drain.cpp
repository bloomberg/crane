#include "sum_drain.h"

SumDrain::t SumDrain::build(uint64_t n, SumDrain::t acc) {
  // Tail recursion as a loop.
  SumDrain::t cur_acc = std::move(acc);
  while (n != 0) {
    cur_acc = t::n(Sum<uint64_t, SumDrain::t>::inr(std::move(cur_acc)));
    --n;
  }
  return cur_acc;
}

uint64_t SumDrain::depth(const SumDrain::t &x) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  const SumDrain::t *cur_x = &x;
  while (true) {
    const auto &[s] = std::get<SumDrain::t::N>(cur_x->v());
    auto &&_sv0 = *s;
    if (std::holds_alternative<Sum<uint64_t, SumDrain::t>::Inl>(_sv0.v())) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    } else {
      const auto &[u] = std::get<Sum<uint64_t, SumDrain::t>::Inr>(_sv0.v());
      ++_pending;
      cur_x = &u;
    }
  }
}

uint64_t SumDrain::go(uint64_t n) {
  return depth(build(n, t::n(Sum<uint64_t, SumDrain::t>::inl(UINT64_C(0)))));
}
