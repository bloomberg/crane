#include "closure_copy_shares.h"

uint64_t ClosureCopyShares::sum(const List<uint64_t> &l) {
  if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[a0, a1] = std::get<typename List<uint64_t>::Cons>(l.v());
    return a0 + sum(*a1);
  }
}

uint64_t ClosureCopyShares::adder(const List<uint64_t> &l, uint64_t x) {
  return sum(l) + x;
}
