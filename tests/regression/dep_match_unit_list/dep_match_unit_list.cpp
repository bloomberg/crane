#include "dep_match_unit_list.h"

List<uint64_t> DepMatchUnitList::get(const DepMatchUnitList::tg &t) {
  if (std::holds_alternative<DepMatchUnitList::tg::TU>(t.v())) {
    throw std::logic_error("unreachable: impossible dependent match branch");
  }
  const auto &[l] = std::get<DepMatchUnitList::tg::TL>(t.v());
  return l;
}
