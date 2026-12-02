#include "option_closure_escape.h"

uint64_t OptionClosureEscape::sum_values(const OptionClosureEscape::tree &t,
                                         uint64_t x) {
  if (std::holds_alternative<OptionClosureEscape::tree::Leaf>(t.v())) {
    return x;
  } else {
    const auto &[l, v, r] = std::get<OptionClosureEscape::tree::Node>(t.v());
    auto &&_sv0 = *l;
    if (std::holds_alternative<OptionClosureEscape::tree::Leaf>(_sv0.v())) {
      return v + x;
    } else {
      const auto &[_, lv, _] =
          std::get<OptionClosureEscape::tree::Node>(_sv0.v());
      auto &&_sv1 = *r;
      if (std::holds_alternative<OptionClosureEscape::tree::Leaf>(_sv1.v())) {
        return lv + x;
      } else {
        const auto &[_, rv, _] =
            std::get<OptionClosureEscape::tree::Node>(_sv1.v());
        return lv + rv + v + x;
      }
    }
  }
}

std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t>
OptionClosureEscape::pair_escape(OptionClosureEscape::tree t) {
  return std::make_pair(
      crane::fn<uint64_t(uint64_t)>([=, t = std::move(t)](uint64_t _x0)
                                        -> uint64_t {
        return sum_values(t, _x0);
      }),
      UINT64_C(42));
}

std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t>
OptionClosureEscape::match_pair(const OptionClosureEscape::tree &t) {
  if (std::holds_alternative<OptionClosureEscape::tree::Leaf>(t.v())) {
    return std::make_pair(
        crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x; }),
        UINT64_C(0));
  } else {
    const auto &[l, v, _] = std::get<OptionClosureEscape::tree::Node>(t.v());
    const OptionClosureEscape::tree &l_value = *l;
    return std::make_pair(
        crane::fn<uint64_t(uint64_t)>([=, l_value = l_value](uint64_t _x0)
                                          -> uint64_t {
          return sum_values(l_value, _x0);
        }),
        v);
  }
}
