#include "list_map_stack_overflow.h"

List<uint64_t> ListMapStackOverflow::bld(uint64_t n, List<uint64_t> acc) {
  // Tail recursion as a loop.
  List<uint64_t> cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t j = n - 1;
    cur_acc = List<uint64_t>::cons(j, std::move(cur_acc));
    n = j;
  }
  return cur_acc;
}

uint64_t ListMapStackOverflow::run(uint64_t k) {
  return bld(k + 200000, List<uint64_t>::nil()).template map<uint64_t>(
                     [](uint64_t x) { return x + 1; })
             .template fold_left<uint64_t>(
                     [](uint64_t _x0, uint64_t _x1) -> uint64_t {
                       return _x0 + _x1;
                     },
                     UINT64_C(0));
}
