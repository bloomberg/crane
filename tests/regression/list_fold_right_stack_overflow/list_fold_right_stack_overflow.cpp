#include "list_fold_right_stack_overflow.h"

List<uint64_t> ListFoldRightStackOverflow::bld(uint64_t n, List<uint64_t> acc) {
  // Tail recursion as a loop.
  List<uint64_t> cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t j = n - 1;
    cur_acc = List<uint64_t>::cons(j, std::move(cur_acc));
    n = j;
  }
  return cur_acc;
}

uint64_t ListFoldRightStackOverflow::run(uint64_t k) {
  return bld(k + 200000, List<uint64_t>::nil()).template fold_right<uint64_t>(
                     [](uint64_t _x0, uint64_t _x1) -> uint64_t {
                       return _x0 + _x1;
                     },
                     UINT64_C(0));
}
