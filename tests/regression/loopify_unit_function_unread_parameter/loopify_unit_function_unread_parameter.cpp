#include "loopify_unit_function_unread_parameter.h"

void LoopifyUnitFunctionUnreadParameter::p(uint64_t n, bool) {
  while (n != 0) {
    --n;
  }
}

bool Nat::even(uint64_t n) {
  while (n != 0) {
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      return false;
    }
    uint64_t n_ = n0 - 1;
    n = n_;
  }
  return true;
}
