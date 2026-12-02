#include "match_ctor_closure.h"

MatchCtorClosure::fn_box
MatchCtorClosure::match_and_box(const MatchCtorClosure::tree &t) {
  if (std::holds_alternative<MatchCtorClosure::tree::Leaf>(t.v())) {
    return fn_box::box([](uint64_t x) { return x; });
  } else {
    const auto &[l, _, _] = std::get<MatchCtorClosure::tree::Node>(t.v());
    const MatchCtorClosure::tree &l_value = *l;
    return fn_box::box([=, l_value = l_value](uint64_t _x0) -> uint64_t {
      return l_value.sum_values(_x0);
    });
  }
}
