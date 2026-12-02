#include "let_fix_hoisted_template.h"

List<uint64_t> LetFixHoistedTemplate::reverse_onto(const List<uint64_t> &l) {
  List<uint64_t> acc = List<uint64_t>::nil();
  // Tail recursion as a loop.
  List<uint64_t> cur_acc = std::move(acc);
  const List<uint64_t> *cur_xs = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
      return cur_acc;
    } else {
      const auto &[x, rest] = std::get<List<uint64_t>::Cons>(cur_xs->v());
      cur_acc = List<uint64_t>::cons(x, std::move(cur_acc));
      cur_xs = rest.get();
    }
  }
}
