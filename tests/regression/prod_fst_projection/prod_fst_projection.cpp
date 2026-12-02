#include "prod_fst_projection.h"

ProdFstProjection::t ProdFstProjection::build(uint64_t n,
                                              ProdFstProjection::t acc) {
  // Tail recursion as a loop.
  ProdFstProjection::t cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t m = n - 1;
    cur_acc = t::n(std::make_pair(std::move(cur_acc), n));
    n = m;
  }
  return cur_acc;
}

uint64_t ProdFstProjection::depth(const ProdFstProjection::t &x) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  ProdFstProjection::t cur_x = x;
  while (true) {
    if (std::holds_alternative<ProdFstProjection::t::L>(cur_x.v_mut())) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    } else {
      auto &[p] = std::get<ProdFstProjection::t::N>(cur_x.v_mut());
      ++_pending;
      cur_x = p->first;
    }
  }
}

uint64_t ProdFstProjection::go(uint64_t n) { return depth(build(n, t::l())); }
