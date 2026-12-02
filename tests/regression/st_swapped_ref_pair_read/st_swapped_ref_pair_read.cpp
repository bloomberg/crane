#include "st_swapped_ref_pair_read.h"

uint64_t STSwappedRefPairRead::g() {
  std::shared_ptr<std::pair<uint64_t, uint64_t>> r0 =
      std::make_shared<std::pair<uint64_t, uint64_t>>(
          std::make_pair(UINT64_C(7), UINT64_C(9)));
  std::shared_ptr<std::pair<uint64_t, uint64_t>> r1 =
      std::make_shared<std::pair<uint64_t, uint64_t>>(
          std::make_pair(UINT64_C(5), UINT64_C(7)));
  uint64_t k = 3;
  uint64_t acc = 2;
  // Tail recursion as a loop.
  std::shared_ptr<std::pair<uint64_t, uint64_t>> cur_q = r1;
  std::shared_ptr<std::pair<uint64_t, uint64_t>> cur_p = r0;
  uint64_t cur_acc = acc;
  uint64_t cur_k = k;
  while (cur_k != 0) {
    uint64_t k_ = cur_k - 1;
    auto [u, _] = *cur_q;
    std::shared_ptr<std::pair<uint64_t, uint64_t>> _next_q = cur_p;
    std::shared_ptr<std::pair<uint64_t, uint64_t>> _next_p = cur_q;
    cur_acc = cur_acc + u;
    cur_k = k_;
    cur_q = std::move(_next_q);
    cur_p = std::move(_next_p);
  }
  return cur_acc;
}
