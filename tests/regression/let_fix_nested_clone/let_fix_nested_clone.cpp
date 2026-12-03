#include "let_fix_nested_clone.h"

uint64_t LetFixNestedClone::sum_nested(const List<List<uint64_t>> &ll) {
  uint64_t acc = 0;
  uint64_t cur_acc = acc;
  const List<List<uint64_t>> *cur_xss = &ll;
  while (const auto *c0 =
             std::get_if<List<List<uint64_t>>::Cons>(&cur_xss->v())) {
    const auto &[xs, rest] = *c0;
    auto inner = [&](const List<uint64_t> &ys, uint64_t a) -> uint64_t {
      const List<uint64_t> *cur_ys = &ys;
      while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_ys->v())) {
        const auto &[y, ys_] = *c;
        a = a + y;
        cur_ys = ys_.get();
      }
      return a;
    };
    cur_acc = inner(xs, UINT64_C(0)) + cur_acc;
    cur_xss = rest.get();
  }
  return cur_acc;
}

uint64_t LetFixNestedClone::count_nested(const List<List<uint64_t>> &ll) {
  uint64_t acc = 0;
  uint64_t cur_acc = acc;
  const List<List<uint64_t>> *cur_xss = &ll;
  while (const auto *c0 =
             std::get_if<List<List<uint64_t>>::Cons>(&cur_xss->v())) {
    const auto &[xs, rest] = *c0;
    auto inner = [&](const List<uint64_t> &ys, uint64_t n) -> uint64_t {
      const List<uint64_t> *cur_ys = &ys;
      while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_ys->v())) {
        const auto &[_, ys_] = *c;
        ++n;
        cur_ys = ys_.get();
      }
      return n;
    };
    cur_acc = inner(xs, UINT64_C(0)) + cur_acc;
    cur_xss = rest.get();
  }
  return cur_acc;
}
