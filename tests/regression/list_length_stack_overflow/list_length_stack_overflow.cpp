#include "list_length_stack_overflow.h"

List<uint64_t> ListLengthStackOverflow::bld(uint64_t n, List<uint64_t> acc) {
  List<uint64_t> cur_acc = std::move(acc);
  while (n != 0) {
    --n;
    cur_acc = List<uint64_t>::cons(n, std::move(cur_acc));
  }
  return cur_acc;
}

uint64_t ListLengthStackOverflow::run(uint64_t k) {
  return bld(k + 200000, List<uint64_t>::nil()).length();
}
