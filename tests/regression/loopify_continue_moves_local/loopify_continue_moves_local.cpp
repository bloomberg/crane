#include "loopify_continue_moves_local.h"

List<uint64_t> LoopifyContinueMovesLocal::count_down(uint64_t n,
                                                     List<uint64_t> acc) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  List<uint64_t> _loop_acc = std::move(acc);
  while (true) {
    if (n <= 0) {
      return _loop_acc;
    }
    uint64_t m = n - 1;
    _loop_acc = List<uint64_t>::cons(m, std::move(_loop_acc));
    n = m;
  }
}

std::pair<List<uint64_t>, uint64_t>
LoopifyContinueMovesLocal::count_both(uint64_t n, const List<uint64_t> &acc,
                                      uint64_t k) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  List<uint64_t> _loop_acc = acc;
  while (true) {
    if (n <= 0) {
      return std::make_pair(_loop_acc, k);
    }
    uint64_t m = n - 1;
    List<uint64_t> next = List<uint64_t>::cons(m, _loop_acc);
    k = k + next.length();
    _loop_acc = std::move(next);
    n = m;
  }
}

std::pair<List<uint64_t>, List<uint64_t>>
LoopifyContinueMovesLocal::split_off(uint64_t n, const List<uint64_t> &acc,
                                     const List<uint64_t> &rest) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  List<uint64_t> _loop_rest = rest;
  List<uint64_t> _loop_acc = acc;
  while (true) {
    if (n <= 0) {
      return std::make_pair(_loop_acc, _loop_rest);
    }
    uint64_t m = n - 1;
    List<uint64_t> next = List<uint64_t>::cons(m, _loop_acc);
    _loop_rest = next.tl();
    _loop_acc = std::move(next);
    n = m;
  }
}

std::pair<List<uint64_t>, List<uint64_t>>
LoopifyContinueMovesLocal::peel(uint64_t n, const List<uint64_t> &acc,
                                const List<uint64_t> &rest) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  List<uint64_t> _loop_rest = rest;
  List<uint64_t> _loop_acc = acc;
  while (true) {
    if (n <= 0) {
      return std::make_pair(_loop_acc, _loop_rest);
    }
    uint64_t m = n - 1;
    List<uint64_t> next = List<uint64_t>::cons(m, _loop_acc);
    if (std::holds_alternative<typename List<uint64_t>::Nil>(next.v())) {
      return std::make_pair(_loop_acc, _loop_rest);
    } else {
      const auto &[_, a1] = std::get<typename List<uint64_t>::Cons>(next.v());
      _loop_rest = List<uint64_t>(*a1);
      _loop_acc = next;
      n = m;
    }
  }
}
