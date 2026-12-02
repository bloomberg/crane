#include "let_fix_ycomb_byref.h"

uint64_t LetFixYcombByref::sum_list(const List<uint64_t> &l) {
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

List<uint64_t> LetFixYcombByref::zip_sum(const List<uint64_t> &xs,
                                         const List<uint64_t> &ys) {
  if (std::holds_alternative<List<uint64_t>::Nil>(xs.v())) {
    return List<uint64_t>::nil();
  } else {
    const auto &[x, xs_] = std::get<List<uint64_t>::Cons>(xs.v());
    if (std::holds_alternative<List<uint64_t>::Nil>(ys.v())) {
      return List<uint64_t>::nil();
    } else {
      const auto &[y, ys_] = std::get<List<uint64_t>::Cons>(ys.v());
      return List<uint64_t>::cons(x + y, zip_sum(*xs_, *ys_));
    }
  }
}

List<uint64_t> LetFixYcombByref::countdown(uint64_t k) {
  if (k == 0) {
    return List<uint64_t>::nil();
  }
  uint64_t k_ = k - 1;
  return List<uint64_t>::cons(k, countdown(k_));
}
