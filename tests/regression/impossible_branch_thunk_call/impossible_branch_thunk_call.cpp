#include "impossible_branch_thunk_call.h"

uint64_t
ImpossibleBranchThunkCall::val(const ImpossibleBranchThunkCall::tagged &t) {
  if (std::holds_alternative<ImpossibleBranchThunkCall::tagged::TL>(t.v())) {
    throw std::logic_error("unreachable");
  } else {
    const auto &[n] = std::get<ImpossibleBranchThunkCall::tagged::TN>(t.v());
    return n;
  }
}

uint64_t
ImpossibleBranchThunkCall::len(const ImpossibleBranchThunkCall::tagged &t) {
  if (std::holds_alternative<ImpossibleBranchThunkCall::tagged::TN>(t.v())) {
    throw std::logic_error("unreachable");
  } else {
    const auto &[l] = std::get<ImpossibleBranchThunkCall::tagged::TL>(t.v());
    return l.length();
  }
}

uint64_t ImpossibleBranchThunkCall::run(uint64_t k) {
  return val(tagged::tn(k + 3)) +
         len(tagged::tl(List<uint64_t>::cons(
             1, List<uint64_t>::cons(2, List<uint64_t>::nil()))));
}
