#include "ctor_field_shadows_type.h"

uint64_t CtorFieldShadowsType::total(const CtorFieldShadowsType::t &x) {
  const auto &[a, b] = x;
  return a + b;
}
