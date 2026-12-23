#include "loopify_unit_two_self_calls_control_ir.h"

void LoopifyUnitTwoSelfCallsControlIr::p(uint64_t n) {
  while (n != 0) {
    --n;
    p(n);
  }
}
