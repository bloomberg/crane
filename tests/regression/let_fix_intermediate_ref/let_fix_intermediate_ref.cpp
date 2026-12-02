#include "let_fix_intermediate_ref.h"

uint64_t LetFixIntermediateRef::sum_heads(const List<List<uint64_t>> &ll) {
  uint64_t acc = 0;
  // Tail recursion as a loop.
  uint64_t cur_acc = acc;
  const List<List<uint64_t>> *cur_xss = &ll;
  while (true) {
    if (std::holds_alternative<List<List<uint64_t>>::Nil>(cur_xss->v())) {
      return cur_acc;
    } else {
      const auto &[xs, rest] =
          std::get<List<List<uint64_t>>::Cons>(cur_xss->v());
      uint64_t hd = [&]() {
        if (std::holds_alternative<List<uint64_t>::Nil>(xs.v())) {
          return UINT64_C(0);
        } else {
          const auto &[x, _] = std::get<List<uint64_t>::Cons>(xs.v());
          return x;
        }
      }();
      cur_acc = cur_acc + hd;
      cur_xss = rest.get();
    }
  }
}

uint64_t LetFixIntermediateRef::zip_sum(const List<uint64_t> &l1,
                                        const List<uint64_t> &l2) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l1.v())) {
    return 0;
  } else {
    const auto &[x, r1] = std::get<List<uint64_t>::Cons>(l1.v());
    if (std::holds_alternative<List<uint64_t>::Nil>(l2.v())) {
      return 0;
    } else {
      const auto &[y, r2] = std::get<List<uint64_t>::Cons>(l2.v());
      return x + y + zip_sum(*r1, *r2);
    }
  }
}
