#include "prod_fst_projection.h"

ProdFstProjection::t ProdFstProjection::build(uint64_t n,
                                              ProdFstProjection::t acc) {
  ProdFstProjection::t cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t m = n - 1;
    cur_acc = t::n(std::make_pair(std::move(cur_acc), n));
    n = m;
  }
  return cur_acc;
}

uint64_t ProdFstProjection::depth(const ProdFstProjection::t &x) {
  std::size_t _pending = 0;
  ProdFstProjection::t cur_x = x;
  while (auto *n = std::get_if<ProdFstProjection::t::N>(&cur_x.v_mut())) {
    const auto &[p] = *n;
    ++_pending;
    cur_x = p->first;
  }
  return _pending;
}

uint64_t ProdFstProjection::go(uint64_t n) { return depth(build(n, t::l())); }
