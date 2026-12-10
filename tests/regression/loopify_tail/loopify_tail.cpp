#include "loopify_tail.h"

bool LoopifyTail::member(uint64_t x, const LoopifyTail::list<uint64_t> &l) {
  const LoopifyTail::list<uint64_t> *cur_l = &l;
  while (const auto *c =
             std::get_if<LoopifyTail::list<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[y, ys] = *c;
    if (x == y) {
      return true;
    }
    cur_l = ys.get();
  }
  return false;
}

uint64_t LoopifyTail::nth(uint64_t n, const LoopifyTail::list<uint64_t> &l,
                          uint64_t default_) {
  const LoopifyTail::list<uint64_t> *cur_l = &l;
  while (const auto *c =
             std::get_if<LoopifyTail::list<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    if (n == 0) {
      return x;
    }
    cur_l = xs.get();
    n = crane::saturating_sub(n, UINT64_C(1));
  }
  return default_;
}

uint64_t
LoopifyTail::lookup(uint64_t key,
                    const LoopifyTail::list<std::pair<uint64_t, uint64_t>> &l) {
  const LoopifyTail::list<std::pair<uint64_t, uint64_t>> *cur_l = &l;
  while (
      const auto *c =
          std::get_if<LoopifyTail::list<std::pair<uint64_t, uint64_t>>::Cons>(
              &cur_l->v())) {
    const auto &[p, rest] = *c;
    if (p.first == key) {
      return p.second;
    }
    cur_l = rest.get();
  }
  return 0;
}
