#include "nonatomic_rc_stm_shared.h"

uint64_t NonatomicRcSTMShared::len(const NonatomicRcSTMShared::lst &l) {
  if (std::holds_alternative<NonatomicRcSTMShared::lst::Nil>(l.v())) {
    return 0;
  }
  const auto &[_, r] = std::get<NonatomicRcSTMShared::lst::Cons>(l.v());
  return len(*r) + 1;
}

stm::TVar<NonatomicRcSTMShared::lst> NonatomicRcSTMShared::make() {
  return stm::atomically(
      [&] { return stm::newTVar<NonatomicRcSTMShared::lst>(lst::nil()); });
}

void NonatomicRcSTMShared::push(const stm::TVar<NonatomicRcSTMShared::lst> &t,
                                uint64_t n) {
  stm::atomically([&] {
    return [&]() {
      stm::writeTVar(t, lst::cons(n, stm::readTVar(t)));
      return std::monostate{};
    }();
  });
}

uint64_t
NonatomicRcSTMShared::size(const stm::TVar<NonatomicRcSTMShared::lst> &t) {
  return stm::atomically([&] {
    return [&]() { return len(stm::readTVar(t)); }();
  });
}
