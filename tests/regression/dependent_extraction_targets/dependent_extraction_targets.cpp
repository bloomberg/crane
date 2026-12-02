#include "dependent_extraction_targets.h"

uint64_t DependentExtractionTargets::Inner::f(
    const DependentExtractionTargets::Inner::t &x) {
  if (std::holds_alternative<DependentExtractionTargets::Inner::t::A>(x.v())) {
    return 0;
  } else {
    const auto &[n] = std::get<DependentExtractionTargets::Inner::t::B>(x.v());
    return n;
  }
}

uint64_t
DependentExtractionTargets::A::get(const DependentExtractionTargets::A::t &x) {
  const auto &[n] = x;
  return n;
}
