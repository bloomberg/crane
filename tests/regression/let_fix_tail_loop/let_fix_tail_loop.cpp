#include "let_fix_tail_loop.h"

uint64_t LetFixTailLoop::sum_list(const List<uint64_t> &l) {
  uint64_t acc = 0;
  uint64_t cur_acc = acc;
  const List<uint64_t> *cur_xs = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_xs->v())) {
    const auto &[x, rest] = *c;
    cur_acc = cur_acc + x;
    cur_xs = rest.get();
  }
  return cur_acc;
}

uint64_t LetFixTailLoop::length_list(const List<uint64_t> &l) {
  uint64_t n = 0;
  uint64_t cur_n = n;
  const List<uint64_t> *cur_xs = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_xs->v())) {
    const auto &[_, rest] = *c;
    ++cur_n;
    cur_xs = rest.get();
  }
  return cur_n;
}
