#include "stated_precondition_param_unused.h"

Nat StatedPreconditionParamUnused::get(const Nat &, const Sig<Nat> &b) {
  // Precondition: b <= _x
  const auto &[x] = b;
  return x;
}
