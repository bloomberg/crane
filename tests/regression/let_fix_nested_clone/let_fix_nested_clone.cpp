#include "let_fix_nested_clone.h"

uint64_t LetFixNestedClone::sum_nested(const List<List<uint64_t>> &ll) {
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
      auto inner = [](const List<uint64_t> &ys, uint64_t a) -> uint64_t {
        // Tail recursion as a loop.
        const List<uint64_t> *cur_ys = &ys;
        while (true) {
          if (std::holds_alternative<List<uint64_t>::Nil>(cur_ys->v())) {
            return a;
          } else {
            const auto &[y, ys_] = std::get<List<uint64_t>::Cons>(cur_ys->v());
            a = a + y;
            cur_ys = ys_.get();
          }
        }
      };
      cur_acc = inner(xs, UINT64_C(0)) + cur_acc;
      cur_xss = rest.get();
    }
  }
}

uint64_t LetFixNestedClone::count_nested(const List<List<uint64_t>> &ll) {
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
      auto inner = [](const List<uint64_t> &ys, uint64_t n) -> uint64_t {
        // Tail recursion as a loop.
        const List<uint64_t> *cur_ys = &ys;
        while (true) {
          if (std::holds_alternative<List<uint64_t>::Nil>(cur_ys->v())) {
            return n;
          } else {
            const auto &[_, ys_] = std::get<List<uint64_t>::Cons>(cur_ys->v());
            ++n;
            cur_ys = ys_.get();
          }
        }
      };
      cur_acc = inner(xs, UINT64_C(0)) + cur_acc;
      cur_xss = rest.get();
    }
  }
}
