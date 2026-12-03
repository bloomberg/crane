#include "hof_closure_escape.h"

uint64_t HofClosureEscape::sum_values(const HofClosureEscape::tree &t,
                                      uint64_t x) {
  if (std::holds_alternative<HofClosureEscape::tree::Leaf>(t.v())) {
    return x;
  }
  const auto &[l, v, r] = std::get<HofClosureEscape::tree::Node>(t.v());
  if (std::holds_alternative<HofClosureEscape::tree::Leaf>(l->v())) {
    return v + x;
  }
  const auto &[_, lv, _] = std::get<HofClosureEscape::tree::Node>(l->v());
  if (std::holds_alternative<HofClosureEscape::tree::Leaf>(r->v())) {
    return lv + x;
  }
  const auto &[_, rv, _] = std::get<HofClosureEscape::tree::Node>(r->v());
  return lv + rv + v + x;
}

std::optional<crane::fn<uint64_t(uint64_t)>>
HofClosureEscape::hof_escape(const HofClosureEscape::tree &t) {
  return wrap_some(
      [=, t = t](uint64_t _x0) -> uint64_t { return sum_values(t, _x0); });
}

uint64_t HofClosureEscape::apply_option(
    const std::optional<crane::fn<uint64_t(uint64_t)>> &o, uint64_t x) {
  if (o.has_value()) {
    const crane::fn<uint64_t(uint64_t)> &f = *o;
    return f(x);
  }
  return x;
}
