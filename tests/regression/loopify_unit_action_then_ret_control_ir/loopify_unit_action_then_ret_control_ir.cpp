#include "loopify_unit_action_then_ret_control_ir.h"

void LoopifyUnitActionThenRetControlIr::p(uint64_t n) {
  while (n != 0) {
    std::cout << "x";
    --n;
  }
}

uint64_t LoopifyUnitActionThenRetControlIr::t() {
  p(3);
  return 1;
}
