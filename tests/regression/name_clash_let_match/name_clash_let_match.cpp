#include "name_clash_let_match.h"

uint64_t
NameClashLetMatch::let_shadows_match(const NameClashLetMatch::either &e) {
  uint64_t a = 100;
  if (std::holds_alternative<NameClashLetMatch::either::Left>(e.v())) {
    const auto &[a0] = std::get<NameClashLetMatch::either::Left>(e.v());
    return a0;
  } else {
    const auto &[b] = std::get<NameClashLetMatch::either::Right>(e.v());
    return b + a;
  }
}

uint64_t
NameClashLetMatch::same_name_branches(const NameClashLetMatch::either &e,
                                      const NameClashLetMatch::triple &t) {
  if (std::holds_alternative<NameClashLetMatch::either::Left>(e.v())) {
    const auto &[val] = std::get<NameClashLetMatch::either::Left>(e.v());
    const auto &[x, y, z] = t;
    return val + x + y + z;
  } else {
    const auto &[val] = std::get<NameClashLetMatch::either::Right>(e.v());
    const auto &[x, y, z] = t;
    return val * x * y * z;
  }
}
