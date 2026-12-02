#include "non_uniform_pair_nest.h"

uint64_t NonUniformPairNest::size(const NonUniformPairNest::nest &n) {
  if (std::holds_alternative<NonUniformPairNest::nest::NZ>(n.v())) {
    return 1;
  } else {
    const auto &[m] = std::get<NonUniformPairNest::nest::NS>(n.v());
    return 2 * size(*m);
  }
}
