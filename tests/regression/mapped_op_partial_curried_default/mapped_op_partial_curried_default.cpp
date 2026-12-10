#include "mapped_op_partial_curried_default.h"

List<crane::fn<uint64_t(uint64_t)>> MappedOpPartialCurriedDefault::fs(
    const std::optional<crane::fn<uint64_t(uint64_t, uint64_t)>> &m,
    const List<uint64_t> &l) {
  return l.template map<crane::fn<uint64_t(uint64_t)>>([&]() {
    crane::fn<uint64_t(uint64_t, uint64_t)> _rg =
        [](const auto &_m, auto _d) { return _m.has_value() ? *_m : _d; }(
            m, crane::fn<uint64_t(uint64_t, uint64_t)>(
                   [](uint64_t x, uint64_t) { return x; }));
    return [=, _rg = std::move(_rg)](uint64_t _rg0_0) {
      return [=, _rg = _rg](uint64_t _rg1_0) { return _rg(_rg0_0, _rg1_0); };
    };
  }());
}

uint64_t MappedOpPartialCurriedDefault::total(
    const std::optional<crane::fn<uint64_t(uint64_t, uint64_t)>> &m) {
  return fs(m, List<uint64_t>::cons(
                   1,
                   List<uint64_t>::cons(2,
                                        List<uint64_t>::nil())))
      .template fold_left<uint64_t>(
          [](uint64_t acc, const crane::fn<uint64_t(uint64_t)> &g) {
            return acc + g(UINT64_C(5));
          },
          UINT64_C(0));
}
