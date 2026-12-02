#include "dep_match_unit_list.h"

List<uint64_t> DepMatchUnitList::get(const DepMatchUnitList::tg &t) {
  if (std::holds_alternative<DepMatchUnitList::tg::TL>(t.v())) {
    const auto &[l] = std::get<DepMatchUnitList::tg::TL>(t.v());
    return l;
  } else {
    throw std::logic_error("unreachable: impossible dependent match branch");
  }
}
