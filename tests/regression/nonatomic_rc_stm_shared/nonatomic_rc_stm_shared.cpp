#include "nonatomic_rc_stm_shared.h"

uint64_t NonatomicRcSTMShared::len(const NonatomicRcSTMShared::lst &l) {
  if (std::holds_alternative<typename NonatomicRcSTMShared::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[_, a1] =
        std::get<typename NonatomicRcSTMShared::lst::Cons>(l.v());
    return (len(*a1) + 1);
  }
}

stm::TVar<NonatomicRcSTMShared::lst> NonatomicRcSTMShared::make() {
  return stm::atomically(
      [&] { return stm::newTVar<NonatomicRcSTMShared::lst>(lst::nil()); });
}

void NonatomicRcSTMShared::push(const stm::TVar<NonatomicRcSTMShared::lst> &t,
                                uint64_t n) {
  {
    stm::atomically([&] {
      return [&]() {
        NonatomicRcSTMShared::lst l = stm::readTVar(t);
        stm::writeTVar(t, lst::cons(n, std::move(l)));
        return std::monostate{};
      }();
    });
  }
}

uint64_t
NonatomicRcSTMShared::size(const stm::TVar<NonatomicRcSTMShared::lst> &t) {
  return stm::atomically([&] {
    return [&]() {
      NonatomicRcSTMShared::lst l = stm::readTVar(t);
      return len(std::move(l));
    }();
  });
}
