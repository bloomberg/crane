#include "loop_variable_dead_store_chain.h"

uint64_t LoopVariableDeadStoreChain::g(uint64_t, uint64_t y) {
  std::shared_ptr<uint64_t> r0 = std::make_shared<uint64_t>(2);
  uint64_t k = 4;
  uint64_t cur_k = k;
  while (cur_k != 0) {
    --cur_k;
    auto h2 = [&](uint64_t j, uint64_t,
                  const std::shared_ptr<uint64_t> &) -> uint64_t {
      while (j != 0) {
        --j;
      }
      return y + 9;
    };
    h2(UINT64_C(3), std::min(UINT64_C(6), cur_k), r0);
  }
  return 0;
}
