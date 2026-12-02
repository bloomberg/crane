#include "loopify_tail.h"

bool LoopifyTail::member(uint64_t x, const LoopifyTail::list<uint64_t> &l) {
  // Tail recursion as a loop.
  const LoopifyTail::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyTail::list<uint64_t>::Nil>(cur_l->v())) {
      return false;
    } else {
      const auto &[y, ys] =
          std::get<LoopifyTail::list<uint64_t>::Cons>(cur_l->v());
      if (x == y) {
        return true;
      }
      cur_l = ys.get();
    }
  }
}

uint64_t LoopifyTail::nth(uint64_t n, const LoopifyTail::list<uint64_t> &l,
                          uint64_t default_) {
  // Tail recursion as a loop.
  const LoopifyTail::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyTail::list<uint64_t>::Nil>(cur_l->v())) {
      return default_;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyTail::list<uint64_t>::Cons>(cur_l->v());
      if (n == 0) {
        return x;
      }
      cur_l = xs.get();
      n = std::sub_sat(n, UINT64_C(1));
    }
  }
}

uint64_t
LoopifyTail::lookup(uint64_t key,
                    const LoopifyTail::list<std::pair<uint64_t, uint64_t>> &l) {
  // Tail recursion as a loop.
  const LoopifyTail::list<std::pair<uint64_t, uint64_t>> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<
            LoopifyTail::list<std::pair<uint64_t, uint64_t>>::Nil>(cur_l->v())) {
      return 0;
    } else {
      const auto &[p, rest] =
          std::get<LoopifyTail::list<std::pair<uint64_t, uint64_t>>::Cons>(
              cur_l->v());
      if (p.first == key) {
        return p.second;
      }
      cur_l = rest.get();
    }
  }
}
