#include "match_closure_escape.h"

MatchClosureEscape::fn_box
MatchClosureEscape::match_arm_box(const MatchClosureEscape::tree &t) {
  if (std::holds_alternative<MatchClosureEscape::tree::Leaf>(t.v())) {
    return fn_box::box([](uint64_t x) { return x; });
  } else {
    const auto &[l, _, _] = std::get<MatchClosureEscape::tree::Node>(t.v());
    const MatchClosureEscape::tree &l_value = *l;
    return fn_box::box([=, l_value = l_value](uint64_t _x0) -> uint64_t {
      return l_value.sum_values(_x0);
    });
  }
}
