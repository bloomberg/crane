#pragma once
/// @file
/// Ephyra round 31: a partial application `pick true h` passed where `twice`'s
/// callable parameter is deduced, at a function type whose argument is itself a
/// function. The inner `twice` writes its type argument curried, as the outer
/// slot states it; `pick` is written at the same grouping, its eta parameter
/// takes it, and `h` is adapted to it. Expected: `d = 4`.

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct TwiceCurriedSlotFlatArgs {
  template <typename A> static A pick(bool b, A x, A y) {
    if (b) {
      return x;
    }
    return y;
  }

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A> &&
             std::is_invocable_r_v<A, F &, const A &>
  static A twice(F &&f, const A &x) {
    return f(f(x));
  }

  template <typename F> static uint64_t h(F &&, uint64_t) { return 4; }

  static inline const uint64_t d = []() {
    return twice<crane::fn<uint64_t(uint64_t)>>(
        twice<crane::fn<
            crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>(
            [](
                crane::fn<crane::fn<uint64_t(uint64_t)>(
                    crane::fn<uint64_t(uint64_t)>)> _x0)
                -> crane::fn<crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)> {
              return pick<crane::fn<
                  crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>(
                  true,
                  [](crane::fn<uint64_t(uint64_t)> _ec0) {
                    return [=, _ec0 = std::move(_ec0)](uint64_t _ec1) {
                      return h(_ec0, _ec1);
                    };
                  },
                  std::move(_x0));
            },
            [](crane::fn<uint64_t(uint64_t)> _ec0) {
              return [=, _ec0 = std::move(_ec0)](uint64_t _ec1) {
                return h(_ec0, _ec1);
              };
            }),
        [](uint64_t) { return UINT64_C(5); })(UINT64_C(3));
  }();
};
