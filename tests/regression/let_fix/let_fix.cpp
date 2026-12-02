#include "let_fix.h"

uint64_t LetFix::local_sum(const List<uint64_t> &l) {
  uint64_t acc = 0;
  // Tail recursion as a loop.
  const List<uint64_t> *cur_xs = &l;
  uint64_t cur_acc = acc;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
      return cur_acc;
    } else {
      const auto &[x, rest] = std::get<List<uint64_t>::Cons>(cur_xs->v());
      cur_xs = rest.get();
      cur_acc = cur_acc + x;
    }
  }
}

List<uint64_t> LetFix::local_flatten(const List<List<uint64_t>> &xss) {
  if (std::holds_alternative<List<List<uint64_t>>::Nil>(xss.v())) {
    return List<uint64_t>::nil();
  } else {
    const auto &[xs, rest] = std::get<List<List<uint64_t>>::Cons>(xss.v());
    auto inner_impl =
        [&](auto &_self_inner, const List<uint64_t> &ys) -> List<uint64_t> {
          if (std::holds_alternative<List<uint64_t>::Nil>(ys.v())) {
            return local_flatten(*rest);
          } else {
            const auto &[y, ys_] = std::get<List<uint64_t>::Cons>(ys.v());
            return List<uint64_t>::cons(y, _self_inner(_self_inner, *ys_));
          }
        };
    return inner_impl(inner_impl, xs);
  }
}

bool LetFix::local_mem(uint64_t n, const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return false;
  } else {
    const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
    if (x == n) {
      return true;
    }
    return local_mem(n, *rest);
  }
}
