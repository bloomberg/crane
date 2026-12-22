#include "nary_function_family_typed_fit.h"

NaryFunctionFamilyTypedFit::nary
NaryFunctionFamilyTypedFit::sumn(uint64_t n, uint64_t acc) {
  if (n == 0) {
    return acc;
  }
  uint64_t m = n - 1;
  return crane_erase_fn([=](uint64_t x) { return sumn(m, acc + x); });
}
