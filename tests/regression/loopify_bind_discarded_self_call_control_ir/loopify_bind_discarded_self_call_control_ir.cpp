#include "loopify_bind_discarded_self_call_control_ir.h"

uint64_t LoopifyBindDiscardedSelfCallControlIr::p(uint64_t n) {
  while (n != 0) {
    uint64_t k = n - 1;
    p(k);
    n = k;
  }
  std::cout << "z";
  return 1;
}

uint64_t LoopifyBindDiscardedSelfCallControlIr::t() { return p(2); }
