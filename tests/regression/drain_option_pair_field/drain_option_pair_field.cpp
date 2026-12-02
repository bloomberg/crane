#include "drain_option_pair_field.h"

uint64_t DrainOptionPairField::depth(const DrainOptionPairField::t &x) {
  const auto &[o] = std::get<DrainOptionPairField::t::C>(x.v());
  if ((*o).has_value()) {
    const std::pair<DrainOptionPairField::t, uint64_t> &p = **o;
    return 1 + depth(p.first);
  }
  return 0;
}
