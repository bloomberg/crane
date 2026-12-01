#include "inline_skipped_instance_let.h"

void InlineSkippedInstanceLet::bump(const stm::TVar<uint64_t> &x) {
  uint64_t v = stm::readTVar(x);
  stm::writeTVar(x, (v + 1));
}

uint64_t InlineSkippedInstanceLet::increment(uint64_t x) {
  stm::TVar<uint64_t> c =
      stm::atomically([&] { return stm::newTVar<uint64_t>(x); });
  stm::atomically([&] {
    return [&]() {
      auto h = ;
      uint64_t v = stm::readTVar(c);
      stm::writeTVar(c, (v + 1));
      return std::monostate{};
    }();
  });
  return stm::atomically([&] { return stm::readTVar(c); });
}
