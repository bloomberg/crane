#include "pair_closure_escape.h"

uint64_t PairClosureEscape::sum_values(const PairClosureEscape::tree &t,
                                       uint64_t x) {
  if (std::holds_alternative<PairClosureEscape::tree::Leaf>(t.v())) {
    return x;
  }
  const auto &[l, v, r] = std::get<PairClosureEscape::tree::Node>(t.v());
  if (std::holds_alternative<PairClosureEscape::tree::Leaf>(l->v())) {
    return v + x;
  }
  const auto &[_, lv, _] = std::get<PairClosureEscape::tree::Node>(l->v());
  if (std::holds_alternative<PairClosureEscape::tree::Leaf>(r->v())) {
    return lv + x;
  }
  const auto &[_, rv, _] = std::get<PairClosureEscape::tree::Node>(r->v());
  return lv + rv + v + x;
}

std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t>
PairClosureEscape::pair_escape(PairClosureEscape::tree t) {
  return std::make_pair(
      crane::fn<uint64_t(uint64_t)>([=, t = std::move(t)](uint64_t _x0)
                                        -> uint64_t {
        return sum_values(t, _x0);
      }),
      UINT64_C(0));
}

uint64_t PairClosureEscape::use_pair(
    const std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t> &p) {
  return p.first(p.second);
}
