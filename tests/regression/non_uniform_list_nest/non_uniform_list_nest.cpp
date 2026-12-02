#include "non_uniform_list_nest.h"

uint64_t NonUniformListNest::depth(const NonUniformListNest::n2 &x) {
  if (std::holds_alternative<NonUniformListNest::n2::Z2>(x.v())) {
    return 0;
  } else {
    const auto &[y] = std::get<NonUniformListNest::n2::S2>(x.v());
    return depth(*y) + 1;
  }
}
