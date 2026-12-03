#include "dep_match_unit_fun.h"

uint64_t DepMatchUnitFun::get(const DepMatchUnitFun::tg &t, uint64_t x) {
  if (std::holds_alternative<DepMatchUnitFun::tg::TU>(t.v())) {
    throw std::logic_error("unreachable: impossible dependent match branch");
  }
  const auto &[f] = std::get<DepMatchUnitFun::tg::TF>(t.v());
  return f(x);
}
