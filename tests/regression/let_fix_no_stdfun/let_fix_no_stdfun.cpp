#include "let_fix_no_stdfun.h"

uint64_t LetFixNoStdfun::sum_list(const List<uint64_t> &l) {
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

uint64_t LetFixNoStdfun::flat_map_sum(const List<List<uint64_t>> &xss) {
  if (std::holds_alternative<List<List<uint64_t>>::Nil>(xss.v())) {
    return 0;
  }
  const auto &[xs, rest] = std::get<List<List<uint64_t>>::Cons>(xss.v());
  auto inner_sum = [&](const List<uint64_t> &ys, uint64_t acc) -> uint64_t {
    const List<uint64_t> *cur_ys = &ys;
    while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_ys->v())) {
      const auto &[y, ys_] = *c;
      acc = acc + y;
      cur_ys = ys_.get();
    }
    return acc;
  };
  return inner_sum(xs, UINT64_C(0)) + flat_map_sum(*rest);
}

List<uint64_t> LetFixNoStdfun::flatten(const List<List<uint64_t>> &xss) {
  if (std::holds_alternative<List<List<uint64_t>>::Nil>(xss.v())) {
    return List<uint64_t>::nil();
  }
  const auto &[xs, rest] = std::get<List<List<uint64_t>>::Cons>(xss.v());
  auto inner_impl =
      [&](auto &_self_inner, const List<uint64_t> &ys) -> List<uint64_t> {
        if (std::holds_alternative<List<uint64_t>::Nil>(ys.v())) {
          return flatten(*rest);
        }
        const auto &[y, ys_] = std::get<List<uint64_t>::Cons>(ys.v());
        return List<uint64_t>::cons(y, _self_inner(_self_inner, *ys_));
      };
  return inner_impl(inner_impl, xs);
}
