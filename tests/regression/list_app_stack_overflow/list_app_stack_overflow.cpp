#include "list_app_stack_overflow.h"

List<uint64_t> ListAppStackOverflow::bld(uint64_t n, List<uint64_t> acc) {
  // Tail recursion as a loop.
  List<uint64_t> cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t j = n - 1;
    cur_acc = List<uint64_t>::cons(j, std::move(cur_acc));
    n = j;
  }
  return cur_acc;
}

uint64_t ListAppStackOverflow::run(uint64_t k) {
  return bld(k + 200000, List<uint64_t>::nil()).app(List<uint64_t>::cons(
                     UINT64_C(1),
                     List<uint64_t>::cons(
                         UINT64_C(2), List<uint64_t>::cons(
                                          UINT64_C(3),
                                          List<uint64_t>::nil()))))
             .template fold_left<uint64_t>(
                     [](uint64_t _x0, uint64_t _x1) -> uint64_t {
                       return _x0 + _x1;
                     },
                     UINT64_C(0));
}
