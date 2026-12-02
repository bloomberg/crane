#include "pair_closure_escape.h"

uint64_t PairClosureEscape::sum_values(const PairClosureEscape::tree &t,
                                       uint64_t x) {
  if (std::holds_alternative<PairClosureEscape::tree::Leaf>(t.v())) {
    return x;
  } else {
    const auto &[l, v, r] = std::get<PairClosureEscape::tree::Node>(t.v());
    auto &&_sv0 = *l;
    if (std::holds_alternative<PairClosureEscape::tree::Leaf>(_sv0.v())) {
      return v + x;
    } else {
      const auto &[_, lv, _] =
          std::get<PairClosureEscape::tree::Node>(_sv0.v());
      auto &&_sv1 = *r;
      if (std::holds_alternative<PairClosureEscape::tree::Leaf>(_sv1.v())) {
        return lv + x;
      } else {
        const auto &[_, rv, _] =
            std::get<PairClosureEscape::tree::Node>(_sv1.v());
        return lv + rv + v + x;
      }
    }
  }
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
