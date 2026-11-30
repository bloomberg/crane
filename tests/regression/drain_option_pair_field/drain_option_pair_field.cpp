#include "drain_option_pair_field.h"

uint64_t DrainOptionPairField::depth(const DrainOptionPairField::t &x) {
  const auto &[a0] = std::get<typename DrainOptionPairField::t::C>(x.v());
  if ((*a0).has_value()) {
    const std::pair<DrainOptionPairField::t, uint64_t> &p = *(*a0);
    return 1 + depth(p.first);
  } else {
    return 0;
  }
}
