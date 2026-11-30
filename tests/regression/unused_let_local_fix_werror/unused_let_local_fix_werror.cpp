#include "unused_let_local_fix_werror.h"

uint64_t UnusedLetLocalFixWerror::f(uint64_t) {
  const List<bool> &_lc1_l0 = List<bool>::nil();
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  const List<bool> *_lc1_loop_l0 = &_lc1_l0;
  while (true) {
    if (std::holds_alternative<typename List<bool>::Nil>(_lc1_loop_l0->v())) {
      return 0;
    } else {
      const auto &[_, a10] =
          std::get<typename List<bool>::Cons>(_lc1_loop_l0->v());
      _lc1_loop_l0 = crane_raw(a10);
    }
  }
}

uint64_t UnusedLetLocalFixWerror::g(uint64_t) {
  const List<bool> &_lc1_l0 = List<bool>::nil();
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  const List<bool> *_lc1_loop_l0 = &_lc1_l0;
  while (true) {
    if (std::holds_alternative<typename List<bool>::Nil>(_lc1_loop_l0->v())) {
      return 3;
    } else {
      const auto &[_, a10] =
          std::get<typename List<bool>::Cons>(_lc1_loop_l0->v());
      _lc1_loop_l0 = crane_raw(a10);
    }
  }
}

uint64_t UnusedLetLocalFixWerror::h(uint64_t s) {
  auto go = [&](const List<uint64_t> &l) -> uint64_t {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    uint64_t _loop_acc = s;
    const List<uint64_t> *_loop_l = &l;
    while (true) {
      if (std::holds_alternative<typename List<uint64_t>::Nil>(_loop_l->v())) {
        return _loop_acc;
      } else {
        const auto &[a0, a1] =
            std::get<typename List<uint64_t>::Cons>(_loop_l->v());
        _loop_acc = a0 + _loop_acc;
        _loop_l = crane_raw(a1);
      }
    }
  };
  go(List<uint64_t>::cons(
      UINT64_C(1), List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())));
  const List<bool> &_lc1_l = List<bool>::nil();
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  const List<bool> *_lc1_loop_l = &_lc1_l;
  while (true) {
    if (std::holds_alternative<typename List<bool>::Nil>(_lc1_loop_l->v())) {
      return 4;
    } else {
      const auto &[_, a10] =
          std::get<typename List<bool>::Cons>(_lc1_loop_l->v());
      _lc1_loop_l = crane_raw(a10);
    }
  }
}
