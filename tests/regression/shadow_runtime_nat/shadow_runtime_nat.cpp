#include "shadow_runtime_nat.h"

::Nat ShadowRuntimeNat::toNat(const ShadowRuntimeNat::Nat &n) {
  if (std::holds_alternative<ShadowRuntimeNat::Nat::O2>(n.v())) {
    return ::Nat::o();
  } else {
    const auto &[k] = std::get<ShadowRuntimeNat::Nat::S2>(n.v());
    return ::Nat::s(toNat(*k));
  }
}
