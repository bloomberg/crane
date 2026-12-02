#include "dep_match_unit_option.h"

std::optional<uint64_t>
DepMatchUnitOption::get(const DepMatchUnitOption::tg &t) {
  if (std::holds_alternative<DepMatchUnitOption::tg::TO>(t.v())) {
    const auto &[o] = std::get<DepMatchUnitOption::tg::TO>(t.v());
    return o;
  } else {
    throw std::logic_error("unreachable: impossible dependent match branch");
  }
}
