#include "let_fix_tail_loop.h"

uint64_t LetFixTailLoop::sum_list(const List<uint64_t> &l) {
  uint64_t acc = 0;
  // Tail recursion as a loop.
  uint64_t cur_acc = acc;
  const List<uint64_t> *cur_xs = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
      return cur_acc;
    } else {
      const auto &[x, rest] = std::get<List<uint64_t>::Cons>(cur_xs->v());
      cur_acc = cur_acc + x;
      cur_xs = rest.get();
    }
  }
}

uint64_t LetFixTailLoop::length_list(const List<uint64_t> &l) {
  uint64_t n = 0;
  // Tail recursion as a loop.
  uint64_t cur_n = n;
  const List<uint64_t> *cur_xs = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
      return cur_n;
    } else {
      const auto &[_, rest] = std::get<List<uint64_t>::Cons>(cur_xs->v());
      ++cur_n;
      cur_xs = rest.get();
    }
  }
}
