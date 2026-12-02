#include "dep_match_unit_bool_idx.h"

uint64_t DepMatchUnitBoolIdx::get(const DepMatchUnitBoolIdx::tagged &t) {
  if (std::holds_alternative<DepMatchUnitBoolIdx::tagged::TA>(t.v())) {
    const auto &[n] = std::get<DepMatchUnitBoolIdx::tagged::TA>(t.v());
    return n;
  } else {
    throw std::logic_error("unreachable: impossible dependent match branch");
  }
}
