#include "todo_inline_custom_symbol.h"

uint64_t TodoInlineCustomSymbol::alias(uint64_t x) {
  return inline_inc_impl(x);
}

uint64_t TodoInlineCustomSymbol::twice(uint64_t n) { return alias(alias(n)); }
