#include "monadic_arg_effect.h"

int64_t MonadicArgEffect::tick(int64_t n) {
  std::cout << std::string("tick") << '\n';
  return n;
}

int64_t MonadicArgEffect::bound(int64_t n) {
  tick(n);
  return n;
}

int64_t MonadicArgEffect::ordered(int64_t n) {
  int64_t x = tick(n);
  int64_t y =
      tick(static_cast<int64_t>((static_cast<uint64_t>(n) + UINT64_C(1)) &
                                UINT64_C(9223372036854775807)));
  return static_cast<int64_t>(
      (static_cast<uint64_t>(y) - static_cast<uint64_t>(x)) &
      UINT64_C(9223372036854775807));
}
