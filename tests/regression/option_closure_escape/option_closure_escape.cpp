#include "option_closure_escape.h"

uint64_t OptionClosureEscape::sum_values(const OptionClosureEscape::tree &t,
                                         uint64_t x) {
  if (std::holds_alternative<typename OptionClosureEscape::tree::Leaf>(t.v())) {
    return x;
  } else {
    const auto &[a0, a1, a2] =
        std::get<typename OptionClosureEscape::tree::Node>(t.v());
    auto &&_sv0 = *a0;
    if (std::holds_alternative<typename OptionClosureEscape::tree::Leaf>(
            _sv0.v())) {
      return a1 + x;
    } else {
      const auto &[_, a10, _] =
          std::get<typename OptionClosureEscape::tree::Node>(_sv0.v());
      auto &&_sv1 = *a2;
      if (std::holds_alternative<typename OptionClosureEscape::tree::Leaf>(
              _sv1.v())) {
        return a10 + x;
      } else {
        const auto &[_, a11, _] =
            std::get<typename OptionClosureEscape::tree::Node>(_sv1.v());
        return a10 + a11 + a1 + x;
      }
    }
  }
}

/// BUG: pair_escape stores a & lambda in a pair.
/// The lambda captures parameter t by reference.
/// When pair_escape returns, t is destroyed → dangling.
std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t>
OptionClosureEscape::pair_escape(OptionClosureEscape::tree t) {
  return std::make_pair(
      crane::fn<uint64_t(uint64_t)>([=, t = std::move(t)](uint64_t _x0)
                                        -> uint64_t {
        return sum_values(std::move(t), _x0);
      }),
      UINT64_C(42));
}

/// BUG: match_pair — & captures _args from visit scope.
std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t>
OptionClosureEscape::match_pair(const OptionClosureEscape::tree &t) {
  if (std::holds_alternative<typename OptionClosureEscape::tree::Leaf>(t.v())) {
    return std::make_pair(
        crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x; }),
        UINT64_C(0));
  } else {
    const auto &[a0, a1, _] =
        std::get<typename OptionClosureEscape::tree::Node>(t.v());
    const OptionClosureEscape::tree &a0_value = *a0;
    return std::make_pair(
        crane::fn<uint64_t(uint64_t)>([=, a0_value = a0_value](uint64_t _x0)
                                          -> uint64_t {
          return sum_values(a0_value, _x0);
        }),
        a1);
  }
}
