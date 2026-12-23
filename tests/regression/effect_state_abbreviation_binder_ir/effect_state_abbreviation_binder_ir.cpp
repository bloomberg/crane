#include "effect_state_abbreviation_binder_ir.h"

uint64_t EffectStateAbbreviationBinderIr::t() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto sret_1 = crane::immortal(sret<uint64_t>(1));
  auto [a, b] = sret_1(UINT64_C(3));
  return a + b;
}
