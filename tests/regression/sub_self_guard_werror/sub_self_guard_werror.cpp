#include "sub_self_guard_werror.h"

unsigned int SubSelfGuardWerror::f(unsigned int) { return 0; }

uint64_t SubSelfGuardWerror::g(uint64_t) { return 0; }

unsigned int SubSelfGuardWerror::h(unsigned int) { return 1; }

unsigned int SubSelfGuardWerror::k(const List<uint64_t> &l, unsigned int acc) {
  if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[_, a1] = std::get<typename List<uint64_t>::Cons>(l.v());
    return k(*a1, acc + 1u);
  }
}
