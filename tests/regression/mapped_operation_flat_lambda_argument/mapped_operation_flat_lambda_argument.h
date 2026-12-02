#pragma once
/// @file
/// Ephyra round 40: `twice` whose `f` is the text operation mapping mb_get
/// applied to a curried `Just` payload and a default, both of type
/// `(nat -> nat) -> nat -> nat`. The default is built at the grouping the call
/// writes the payload at, curried, so the mapping's
/// <tt>_m\.has_value() \? *_m : _d</tt> has one operand type; the closure
/// handed to `twice` takes one argument, as `f`'s slot does. Expected:
/// `t = 10`.

#include "fn.h"
#include <cstdint>
#include <optional>
#include <type_traits>
#include <utility>

struct MappedOperationFlatLambdaArgument {
  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, A> &&
             std::is_invocable_r_v<A, F0 &, const A &>
  static A twice(F0 &&f, const A &x) {
    return f(f(x));
  }

  static inline const uint64_t t = []() {
    return twice<crane::fn<uint64_t(uint64_t)>>(
        []() {
          auto _pa0 = std::optional<crane::fn<
              crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>{
              crane::fn<
                  crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>(
                  [](crane::fn<uint64_t(uint64_t)> k) {
                    return [=, k = std::move(k)](uint64_t n) {
                      return k(n + 1);
                    };
                  })};
          return [=](crane::fn<uint64_t(uint64_t)> _x0)
              -> crane::fn<uint64_t(uint64_t)> {
            return [](const auto &_m, auto _d) {
              return _m.has_value() ? *_m : _d;
            }(_pa0, crane::fn<crane::fn<uint64_t(uint64_t)>(
                        crane::fn<uint64_t(uint64_t)>)>(
                        [](crane::fn<uint64_t(uint64_t)> k) { return k; }))(_x0);
          };
        }(),
        [](uint64_t n) { return n * 2; })(UINT64_C(3));
  }();
};
