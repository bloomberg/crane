#include "prod_drain.h"

ProdDrain::t ProdDrain::build(uint64_t n, ProdDrain::t acc) {
  // Tail recursion as a loop.
  ProdDrain::t cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t m = n - 1;
    cur_acc = t::n(std::make_pair(std::move(cur_acc), n));
    n = m;
  }
  return cur_acc;
}

uint64_t ProdDrain::depth(const ProdDrain::t &x) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  ProdDrain::t cur_x = x;
  while (true) {
    if (std::holds_alternative<ProdDrain::t::L>(cur_x.v_mut())) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    } else {
      auto &[p] = std::get<ProdDrain::t::N>(cur_x.v_mut());
      const auto &[u, _] = *p;
      ++_pending;
      cur_x = u;
    }
  }
}

uint64_t ProdDrain::go(uint64_t n) { return depth(build(n, t::l())); }
