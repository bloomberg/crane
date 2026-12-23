#include "mapped_fold_curried_step_result.h"

std::optional<uint64_t> MappedFoldCurriedStepResult::shifted(uint64_t x) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto twice_1 = crane::immortal(twice<
      crane::fn<std::optional<uint64_t>(uint64_t)>>(
      [](auto _f, const auto &_l, auto _a) {
        for (const auto &_x : _l) _a = _f(_a, _x);
        return _a;
      }(
          [](crane::fn<crane::fn<std::optional<uint64_t>(uint64_t)>(
              crane::fn<std::optional<uint64_t>(uint64_t)>)> acc,
             uint64_t e)
              -> crane::fn<crane::fn<std::optional<uint64_t>(uint64_t)>(crane::fn<std::optional<uint64_t>(uint64_t)>)> {
            return [=, acc = std::move(acc)](
                crane::fn<std::optional<uint64_t>(uint64_t)> g) {
              return [=, acc = acc, g = std::move(g)](uint64_t n) {
                return crane::apply2(acc, g, n * 2 + e);
              };
            };
          },
          [](auto _a0, auto _a1) {
            _a1.push_front(_a0);
            return _a1;
          }(UINT64_C(1), [](auto _a0, auto _a1) {
            _a1.push_front(_a0);
            return _a1;
          }(UINT64_C(2), std::deque<uint64_t>{})),
          crane::fn<crane::fn<std::optional<uint64_t>(uint64_t)>(
              crane::fn<std::optional<uint64_t>(uint64_t)>)>(
              [](crane::fn<std::optional<uint64_t>(uint64_t)> g) {
                return g;
              })),
      [](uint64_t n) { return std::make_optional<uint64_t>(n); }));
  return twice_1(x);
}

std::optional<uint64_t> MappedFoldCurriedStepResult::kept(uint64_t x) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto twice_1 = crane::immortal(twice<
      crane::fn<std::optional<uint64_t>(uint64_t)>>(
      [](auto _f, const auto &_l, auto _a) {
        for (const auto &_x : _l) _a = _f(_a, _x);
        return _a;
      }(
          [](crane::fn<crane::fn<std::optional<uint64_t>(uint64_t)>(
              crane::fn<std::optional<uint64_t>(uint64_t)>)> acc,
             uint64_t)
              -> crane::fn<crane::fn<std::optional<uint64_t>(uint64_t)>(crane::fn<std::optional<uint64_t>(uint64_t)>)> {
            return acc;
          },
          [](auto _a0, auto _a1) {
            _a1.push_front(_a0);
            return _a1;
          }(UINT64_C(1), [](auto _a0, auto _a1) {
            _a1.push_front(_a0);
            return _a1;
          }(UINT64_C(2), std::deque<uint64_t>{})),
          crane::fn<crane::fn<std::optional<uint64_t>(uint64_t)>(
              crane::fn<std::optional<uint64_t>(uint64_t)>)>(
              [](crane::fn<std::optional<uint64_t>(uint64_t)> g) {
                return [=, g = std::move(g)](uint64_t n) { return g(n + 1); };
              })),
      [](uint64_t n) { return std::make_optional<uint64_t>(n); }));
  return twice_1(x);
}

uint64_t MappedFoldCurriedStepResult::get(std::optional<uint64_t> o) {
  if (o.has_value()) {
    const uint64_t &n = *o;
    return n;
  }
  return 0;
}
