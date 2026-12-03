#include "prod_drain.h"

ProdDrain::t ProdDrain::build(uint64_t n, ProdDrain::t acc) {
  ProdDrain::t cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t m = n - 1;
    cur_acc = t::n(std::make_pair(std::move(cur_acc), n));
    n = m;
  }
  return cur_acc;
}

uint64_t ProdDrain::depth(const ProdDrain::t &x) {
  std::size_t _pending = 0;
  ProdDrain::t cur_x = x;
  while (auto *n = std::get_if<ProdDrain::t::N>(&cur_x.v_mut())) {
    const auto &[p] = *n;
    const auto &[u, _] = *p;
    ++_pending;
    cur_x = u;
  }
  return _pending;
}

uint64_t ProdDrain::go(uint64_t n) { return depth(build(n, t::l())); }
