#include "dep_match_unit_option.h"

std::optional<uint64_t>
DepMatchUnitOption::get(const DepMatchUnitOption::tg &t) {
  if (std::holds_alternative<DepMatchUnitOption::tg::TU>(t.v())) {
    throw std::logic_error("unreachable: impossible dependent match branch");
  }
  const auto &[o] = std::get<DepMatchUnitOption::tg::TO>(t.v());
  return o;
}
