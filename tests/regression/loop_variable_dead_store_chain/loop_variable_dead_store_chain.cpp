#include "loop_variable_dead_store_chain.h"

uint64_t LoopVariableDeadStoreChain::g(uint64_t, uint64_t y) {
  std::shared_ptr<uint64_t> r0 = std::make_shared<uint64_t>(UINT64_C(2));
  uint64_t k = 4;
  // Tail recursion as a loop.
  uint64_t cur_k = k;
  while (cur_k != 0) {
    uint64_t k_ = cur_k - 1;
    auto h2 = [&](uint64_t j, uint64_t,
                  const std::shared_ptr<uint64_t> &) -> uint64_t {
      // Tail recursion as a loop.
      while (j != 0) {
        --j;
      }
      return y + 9;
    };
    h2(UINT64_C(3), std::min(UINT64_C(6), k_), r0);
    cur_k = k_;
  }
  return 0;
}
