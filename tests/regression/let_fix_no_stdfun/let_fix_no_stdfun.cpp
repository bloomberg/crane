#include "let_fix_no_stdfun.h"

uint64_t LetFixNoStdfun::sum_list(const List<uint64_t> &l) {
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

uint64_t LetFixNoStdfun::flat_map_sum(const List<List<uint64_t>> &xss) {
  if (std::holds_alternative<List<List<uint64_t>>::Nil>(xss.v())) {
    return 0;
  } else {
    const auto &[xs, rest] = std::get<List<List<uint64_t>>::Cons>(xss.v());
    auto inner_sum = [](const List<uint64_t> &ys, uint64_t acc) -> uint64_t {
      // Tail recursion as a loop.
      const List<uint64_t> *cur_ys = &ys;
      while (true) {
        if (std::holds_alternative<List<uint64_t>::Nil>(cur_ys->v())) {
          return acc;
        } else {
          const auto &[y, ys_] = std::get<List<uint64_t>::Cons>(cur_ys->v());
          acc = acc + y;
          cur_ys = ys_.get();
        }
      }
    };
    return inner_sum(xs, UINT64_C(0)) + flat_map_sum(*rest);
  }
}

List<uint64_t> LetFixNoStdfun::flatten(const List<List<uint64_t>> &xss) {
  if (std::holds_alternative<List<List<uint64_t>>::Nil>(xss.v())) {
    return List<uint64_t>::nil();
  } else {
    const auto &[xs, rest] = std::get<List<List<uint64_t>>::Cons>(xss.v());
    auto inner_impl =
        [&](auto &_self_inner, const List<uint64_t> &ys) -> List<uint64_t> {
          if (std::holds_alternative<List<uint64_t>::Nil>(ys.v())) {
            return flatten(*rest);
          } else {
            const auto &[y, ys_] = std::get<List<uint64_t>::Cons>(ys.v());
            return List<uint64_t>::cons(y, _self_inner(_self_inner, *ys_));
          }
        };
    return inner_impl(inner_impl, xs);
  }
}
