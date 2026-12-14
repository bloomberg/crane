#include "typefix_curried_fn_result.h"

uint64_t TypefixCurriedFnResult::g(std::optional<uint64_t> c, uint64_t n) {
  if (c.has_value()) {
    const uint64_t &k = *c;
    return n + k;
  }
  return n + 10;
}
