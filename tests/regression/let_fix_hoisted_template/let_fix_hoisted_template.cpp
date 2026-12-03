#include "let_fix_hoisted_template.h"

List<uint64_t> LetFixHoistedTemplate::reverse_onto(const List<uint64_t> &l) {
  List<uint64_t> cur_acc = List<uint64_t>::nil();
  const List<uint64_t> *cur_xs = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_xs->v())) {
    const auto &[x, rest] = *c;
    cur_acc = List<uint64_t>::cons(x, std::move(cur_acc));
    cur_xs = rest.get();
  }
  return cur_acc;
}
