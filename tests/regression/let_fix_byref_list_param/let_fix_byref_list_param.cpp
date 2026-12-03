#include "let_fix_byref_list_param.h"

uint64_t LetFixByrefListParam::count_elements(const List<uint64_t> &xs) {
  if (std::holds_alternative<List<uint64_t>::Nil>(xs.v())) {
    return 0;
  }
  const auto &[_, rest] = std::get<List<uint64_t>::Cons>(xs.v());
  return 1 + count_elements(*rest);
}

uint64_t LetFixByrefListParam::sum_with_acc(const List<uint64_t> &l) {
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
