#include "effect_type_abbreviation_undeclared.h"

uint64_t EffectTypeAbbreviationUndeclared::t() {
  auto [s, _] = tick(UINT64_C(3));
  auto [s0, _] = tick(s);
  return s0;
}
