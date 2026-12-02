#include "dep_match_unit_pair.h"

std::pair<uint64_t, uint64_t>
DepMatchUnitPair::get(const DepMatchUnitPair::tg &t) {
  if (std::holds_alternative<DepMatchUnitPair::tg::TP>(t.v())) {
    const auto &[a, b] = std::get<DepMatchUnitPair::tg::TP>(t.v());
    return std::make_pair(a, b);
  } else {
    throw std::logic_error("unreachable: impossible dependent match branch");
  }
}
