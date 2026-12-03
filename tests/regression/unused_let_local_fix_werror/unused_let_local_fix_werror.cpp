#include "unused_let_local_fix_werror.h"

uint64_t UnusedLetLocalFixWerror::f(uint64_t) {
  const List<bool> &l0 = List<bool>::nil();
  const List<bool> *cur_l0 = &l0;
  while (const auto *c = std::get_if<List<bool>::Cons>(&cur_l0->v())) {
    const auto &[_, r] = *c;
    cur_l0 = r.get();
  }
  return 0;
}

uint64_t UnusedLetLocalFixWerror::g(uint64_t) {
  const List<bool> &l0 = List<bool>::nil();
  const List<bool> *cur_l0 = &l0;
  while (const auto *c = std::get_if<List<bool>::Cons>(&cur_l0->v())) {
    const auto &[_, r] = *c;
    cur_l0 = r.get();
  }
  return 3;
}

uint64_t UnusedLetLocalFixWerror::h(uint64_t s) {
  auto go = [&](const List<uint64_t> &l) -> uint64_t {
    uint64_t cur_acc = s;
    const List<uint64_t> *cur_l = &l;
    while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
      const auto &[n, r] = *c;
      cur_acc = n + cur_acc;
      cur_l = r.get();
    }
    return cur_acc;
  };
  go(List<uint64_t>::cons(1, List<uint64_t>::cons(2, List<uint64_t>::nil())));
  const List<bool> &l0 = List<bool>::nil();
  const List<bool> *cur_l0 = &l0;
  while (const auto *c = std::get_if<List<bool>::Cons>(&cur_l0->v())) {
    const auto &[_, r] = *c;
    cur_l0 = r.get();
  }
  return 4;
}
