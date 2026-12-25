#include "SepExtStmCheckRuntimeHeader.h"
#include <stm_adapter.h>

#include "STM.h"

namespace SepExtStmCheckRuntimeHeader {
uint64_t SepExtStmCheckRuntimeHeader::prog(uint64_t n) {
  stm::TVar<uint64_t> x =
      stm::atomically([&] { return stm::newTVar<uint64_t>(n); });
  uint64_t v = stm::atomically([&] {
    return [&]() {
      uint64_t v = stm::readTVar(x);
      STM::check(v < 100);
      return v;
    }();
  });
  return v + 10;
}
} // namespace SepExtStmCheckRuntimeHeader
