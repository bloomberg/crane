#include "loopify_continue_moves_local.h"

List<uint64_t> LoopifyContinueMovesLocal::count_down(uint64_t n,
                                                     List<uint64_t> acc) {
  // Tail recursion as a loop.
  List<uint64_t> cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t m = n - 1;
    cur_acc = List<uint64_t>::cons(m, std::move(cur_acc));
    n = m;
  }
  return cur_acc;
}

std::pair<List<uint64_t>, uint64_t>
LoopifyContinueMovesLocal::count_both(uint64_t n, const List<uint64_t> &acc,
                                      uint64_t k) {
  // Tail recursion as a loop.
  List<uint64_t> cur_acc = acc;
  while (n != 0) {
    uint64_t m = n - 1;
    List<uint64_t> next = List<uint64_t>::cons(m, cur_acc);
    k = k + next.length();
    cur_acc = std::move(next);
    n = m;
  }
  return std::make_pair(cur_acc, k);
}

std::pair<List<uint64_t>, List<uint64_t>>
LoopifyContinueMovesLocal::split_off(uint64_t n, const List<uint64_t> &acc,
                                     const List<uint64_t> &rest) {
  // Tail recursion as a loop.
  List<uint64_t> cur_rest = rest;
  List<uint64_t> cur_acc = acc;
  while (n != 0) {
    uint64_t m = n - 1;
    List<uint64_t> next = List<uint64_t>::cons(m, cur_acc);
    cur_rest = next.tl();
    cur_acc = std::move(next);
    n = m;
  }
  return std::make_pair(cur_acc, cur_rest);
}

std::pair<List<uint64_t>, List<uint64_t>>
LoopifyContinueMovesLocal::peel(uint64_t n, const List<uint64_t> &acc,
                                const List<uint64_t> &rest) {
  // Tail recursion as a loop.
  List<uint64_t> cur_rest = rest;
  List<uint64_t> cur_acc = acc;
  while (n != 0) {
    uint64_t m = n - 1;
    List<uint64_t> next = List<uint64_t>::cons(m, cur_acc);
    if (std::holds_alternative<List<uint64_t>::Nil>(next.v())) {
      return std::make_pair(cur_acc, cur_rest);
    } else {
      const auto &[_, t] = std::get<List<uint64_t>::Cons>(next.v());
      cur_rest = List<uint64_t>(*t);
      cur_acc = next;
      n = m;
    }
  }
  return std::make_pair(cur_acc, cur_rest);
}
