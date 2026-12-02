#include "double_option_nest.h"

DoubleOptionNest::t DoubleOptionNest::wrap(uint64_t k,
                                           const DoubleOptionNest::t &acc) {
  return t::node(k, std::make_optional<std::optional<DoubleOptionNest::t>>(
                        std::make_optional<DoubleOptionNest::t>(acc)));
}

uint64_t DoubleOptionNest::peek(const DoubleOptionNest::t &x) {
  const auto &[k, o] = std::get<DoubleOptionNest::t::Node>(x.v());
  if ((*o).has_value()) {
    const std::optional<DoubleOptionNest::t> &i = **o;
    if (i.has_value()) {
      const DoubleOptionNest::t &u = *i;
      const auto &[j, _] = std::get<DoubleOptionNest::t::Node>(u.v());
      return k + j;
    } else {
      return k + 1;
    }
  } else {
    return k;
  }
}
