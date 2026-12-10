#include "poly_throwing_call.h"

uint64_t PolyThrowingCall::count(uint64_t fuel, uint64_t n) {
  if (fuel == 0) {
    return out_of_fuel<uint64_t>();
  }
  uint64_t f = fuel - 1;
  if (n == 0) {
    return 0;
  }
  uint64_t r = count(f, crane::saturating_sub(n, UINT64_C(1)));
  return r + 1;
}

bool PolyThrowingCall::flag(uint64_t fuel) {
  if (fuel == 0) {
    return out_of_fuel<bool>();
  }
  return true;
}

uint64_t PolyThrowingCall::ok() { return count(10, 3); }

bool PolyThrowingCall::flag_ok() { return flag(1); }
