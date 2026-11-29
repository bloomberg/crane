#pragma once

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct Datatypes {
  template <typename T1> static T1 id(T1 x);
};

struct IdAnyCastFlatFn {
  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1> &&
             std::is_invocable_r_v<T1, F0 &, const T1 &>
  static T1 twice(F0 &&f, const T1 &x) {
    return f(f(x));
  }

  static inline const uint64_t result = []() {
    return twice<crane::fn<uint64_t(uint64_t)>>(
        Datatypes::template id<crane::fn<
            crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>(
            [](crane::fn<uint64_t(uint64_t)> c) {
              return [=, c = std::move(c)](uint64_t n) {
                return c(n) + UINT64_C(1);
              };
            }),
        [](uint64_t n) { return n; })(UINT64_C(0));
  }();
};

template <typename T1> T1 Datatypes::id(T1 x) { return x; }
