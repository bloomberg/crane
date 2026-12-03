#include "persistent_array_default_construction.h"

uint64_t PersistentArrayDefaultConstruction::get0(
    const PersistentArrayDefaultConstruction::t &x) {
  if (std::holds_alternative<PersistentArrayDefaultConstruction::t::E>(x.v())) {
    return 0;
  }
  const auto &[a] = std::get<PersistentArrayDefaultConstruction::t::T0>(x.v());
  return a.get(INT64_C(0));
}
