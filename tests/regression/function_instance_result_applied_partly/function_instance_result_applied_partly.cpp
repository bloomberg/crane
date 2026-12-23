#include "function_instance_result_applied_partly.h"

uint64_t FunctionInstanceResultAppliedPartly::one(uint64_t b, uint64_t f) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto h_1 = crane::immortal(h<crane::fn<
      uint64_t(crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>,
               crane::fn<uint64_t(uint64_t)>, uint64_t)>>(
      List<crane::fn<
          uint64_t(crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>,
                   crane::fn<uint64_t(uint64_t)>, uint64_t)>>::cons(
          [](const crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>,
                                      uint64_t)> &y,
             const crane::fn<uint64_t(uint64_t)> &k,
             uint64_t n) { return y(k, n + 1); },
          List<crane::fn<uint64_t(
              crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>,
              crane::fn<uint64_t(uint64_t)>, uint64_t)>>::nil()),
      [](const crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)> &y,
         const crane::fn<uint64_t(uint64_t)> &x,
         uint64_t x0) { return y(x, x0); }));
  return ap<crane::fn<uint64_t(uint64_t)>>(
      [=](uint64_t n) { return n * 10 + b; },
      [&]() {
        crane::fn<uint64_t(
            crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>,
            crane::fn<uint64_t(uint64_t)>, uint64_t)> _rg = h_1;
        return [=, _rg = std::move(_rg)](
            crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>,
                               uint64_t)> _rg0_0) {
          return [=, _rg = _rg](crane::fn<uint64_t(uint64_t)> _rg1_0) {
            return [=, _rg = _rg, _rg0_0 = _rg0_0](uint64_t _rg2_0) {
              return _rg(_rg0_0, _rg1_0, _rg2_0);
            };
          };
        };
      }()([](const crane::fn<uint64_t(uint64_t)> &k, uint64_t n) {
        return k(n * 2) + k(n);
      }))(f);
}

uint64_t FunctionInstanceResultAppliedPartly::nested(uint64_t b, uint64_t f) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto h_1 = crane::immortal(h<crane::fn<
      uint64_t(crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>,
               crane::fn<uint64_t(uint64_t)>, uint64_t)>>(
      List<crane::fn<
          uint64_t(crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>,
                   crane::fn<uint64_t(uint64_t)>, uint64_t)>>::cons(
          [](const crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>,
                                      uint64_t)> &y,
             const crane::fn<uint64_t(uint64_t)> &x,
             uint64_t x0) { return y(x, x0); },
          List<crane::fn<uint64_t(
              crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>,
              crane::fn<uint64_t(uint64_t)>, uint64_t)>>::nil()),
      [](const crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)> &y,
         const crane::fn<uint64_t(uint64_t)> &x,
         uint64_t x0) { return y(x, x0); }));
  return ap<crane::fn<uint64_t(uint64_t)>>(
      [=](uint64_t n) { return n * 10 + b; },
      [&]() {
        crane::fn<uint64_t(
            crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>,
            crane::fn<uint64_t(uint64_t)>, uint64_t)> _rg = h_1;
        return [=, _rg = std::move(_rg)](
            crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>,
                               uint64_t)> _rg0_0) {
          return [=, _rg = _rg](crane::fn<uint64_t(uint64_t)> _rg1_0) {
            return [=, _rg = _rg, _rg0_0 = _rg0_0](uint64_t _rg2_0) {
              return _rg(_rg0_0, _rg1_0, _rg2_0);
            };
          };
        };
      }()(h<crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>>(
          List<crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>,
                                  uint64_t)>>::nil(),
          [](const crane::fn<uint64_t(uint64_t)> &k, uint64_t n) {
            return k(n) + 1;
          })))(f);
}

uint64_t FunctionInstanceResultAppliedPartly::bound(uint64_t b) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto h_1 = crane::immortal(h<crane::fn<
      uint64_t(crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>,
               crane::fn<uint64_t(uint64_t)>, uint64_t)>>(
      List<crane::fn<
          uint64_t(crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>,
                   crane::fn<uint64_t(uint64_t)>, uint64_t)>>::cons(
          [](const crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>,
                                      uint64_t)> &y,
             const crane::fn<uint64_t(uint64_t)> &k, uint64_t n) {
            return y(
                [=, k = k, y = y](uint64_t _pa0) { return y(k, _pa0); },
                n);
          },
          List<crane::fn<uint64_t(
              crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>,
              crane::fn<uint64_t(uint64_t)>, uint64_t)>>::nil()),
      [](const crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)> &y,
         const crane::fn<uint64_t(uint64_t)> &x,
         uint64_t x0) { return y(x, x0); }));
  crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)> f = [&]() {
    crane::fn<
        uint64_t(crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>,
                 crane::fn<uint64_t(uint64_t)>, uint64_t)> _rg = h_1;
    return [=, _rg = std::move(_rg)](
        crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)> _rg0_0) {
      return [=, _rg = _rg](crane::fn<uint64_t(uint64_t)> _rg1_0,
                            uint64_t _rg1_1) {
        return _rg(_rg0_0, _rg1_0, _rg1_1);
      };
    };
  }()([=](const crane::fn<uint64_t(uint64_t)> &k, uint64_t n) {
    return k(n) * 2 + b;
  });
  return f([](uint64_t n) { return n + 3; }, UINT64_C(4)) * 1000 +
         f([](uint64_t x) { return x + 1; }, UINT64_C(5));
}

uint64_t FunctionInstanceResultAppliedPartly::elements(uint64_t b, uint64_t f) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto ap_1 = crane::immortal(ap<
      crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>>(
      [](const crane::fn<uint64_t(uint64_t)> &k, uint64_t x) { return k(x); },
      from_opt<crane::fn<
          crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>(
              crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>)>>(
          std::make_optional<crane::fn<
              crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>(
                  crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>,
                                     uint64_t)>)>>(crane::fn<
              crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>(
                  crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>,
                                     uint64_t)>)>([](
              crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)> y) {
            return [=, y = std::move(y)](const crane::fn<uint64_t(uint64_t)> &k,
                                         uint64_t n) { return y(k, n) * 3; };
          })),
          [](crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)> y) {
            return y;
          })));
  return ap_1([=](uint64_t n) { return n + b; }, f);
}
