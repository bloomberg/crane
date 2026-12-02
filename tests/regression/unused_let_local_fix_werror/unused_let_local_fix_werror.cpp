#include "unused_let_local_fix_werror.h"

uint64_t UnusedLetLocalFixWerror::f(uint64_t) {
  const List<bool> &l0 = List<bool>::nil();
  // Tail recursion as a loop.
  const List<bool> *cur_l0 = &l0;
  while (true) {
    if (std::holds_alternative<List<bool>::Nil>(cur_l0->v())) {
      return 0;
    } else {
      const auto &[_, r] = std::get<List<bool>::Cons>(cur_l0->v());
      cur_l0 = r.get();
    }
  }
}

uint64_t UnusedLetLocalFixWerror::g(uint64_t) {
  const List<bool> &l0 = List<bool>::nil();
  // Tail recursion as a loop.
  const List<bool> *cur_l0 = &l0;
  while (true) {
    if (std::holds_alternative<List<bool>::Nil>(cur_l0->v())) {
      return 3;
    } else {
      const auto &[_, r] = std::get<List<bool>::Cons>(cur_l0->v());
      cur_l0 = r.get();
    }
  }
}

uint64_t UnusedLetLocalFixWerror::h(uint64_t s) {
  auto go = [&](const List<uint64_t> &l) -> uint64_t {
    // Tail recursion as a loop.
    uint64_t cur_acc = s;
    const List<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
        return cur_acc;
      } else {
        const auto &[n, r] = std::get<List<uint64_t>::Cons>(cur_l->v());
        cur_acc = n + cur_acc;
        cur_l = r.get();
      }
    }
  };
  go(List<uint64_t>::cons(
      UINT64_C(1), List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())));
  const List<bool> &l0 = List<bool>::nil();
  // Tail recursion as a loop.
  const List<bool> *cur_l0 = &l0;
  while (true) {
    if (std::holds_alternative<List<bool>::Nil>(cur_l0->v())) {
      return 4;
    } else {
      const auto &[_, r] = std::get<List<bool>::Cons>(cur_l0->v());
      cur_l0 = r.get();
    }
  }
}
