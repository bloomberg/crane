#include "function_type_argument_curried.h"

uint64_t FunctionTypeArgumentCurried::f2(uint64_t a, uint64_t x) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto idp_1 =
      crane::immortal(idp<crane::fn<uint64_t(uint64_t, uint64_t)>>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; }));
  return idp_1(a, x);
}

uint64_t
FunctionTypeArgumentCurried::ev(const FunctionTypeArgumentCurried::t &x) {
  const auto &[a, b, c] = x;
  return a + b + c;
}
