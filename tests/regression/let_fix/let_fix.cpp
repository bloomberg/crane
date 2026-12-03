#include "let_fix.h"

uint64_t LetFix::local_sum(const List<uint64_t> &l) {
  uint64_t acc = 0;
  const List<uint64_t> *cur_xs = &l;
  uint64_t cur_acc = acc;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_xs->v())) {
    const auto &[x, rest] = *c;
    cur_xs = rest.get();
    cur_acc = cur_acc + x;
  }
  return cur_acc;
}

List<uint64_t> LetFix::local_flatten(const List<List<uint64_t>> &xss) {
  if (std::holds_alternative<List<List<uint64_t>>::Nil>(xss.v())) {
    return List<uint64_t>::nil();
  }
  const auto &[xs, rest] = std::get<List<List<uint64_t>>::Cons>(xss.v());
  auto inner_impl =
      [&](auto &_self_inner, const List<uint64_t> &ys) -> List<uint64_t> {
        if (std::holds_alternative<List<uint64_t>::Nil>(ys.v())) {
          return local_flatten(*rest);
        }
        const auto &[y, ys_] = std::get<List<uint64_t>::Cons>(ys.v());
        return List<uint64_t>::cons(y, _self_inner(_self_inner, *ys_));
      };
  return inner_impl(inner_impl, xs);
}

bool LetFix::local_mem(uint64_t n, const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return false;
  }
  const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
  if (x == n) {
    return true;
  }
  return local_mem(n, *rest);
}
