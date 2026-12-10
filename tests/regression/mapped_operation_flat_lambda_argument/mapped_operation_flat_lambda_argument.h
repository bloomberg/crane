#pragma once
/// @file
/// Ephyra round 40: `twice` whose `f` is the text operation mapping `mb_get`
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
  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A> &&
             std::is_invocable_r_v<A, F &, const A &>
  static A twice(F &&f, const A &x) {
    return f(f(x));
  }

  static inline const uint64_t t = []() {
    return twice<crane::fn<uint64_t(uint64_t)>>(
        []() {
          crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)> _rg =
              [](const auto &_m, auto _d) { return _m.has_value() ? *_m : _d; }(
                  std::optional<crane::fn<crane::fn<uint64_t(uint64_t)>(
                      crane::fn<uint64_t(uint64_t)>)>>{crane::fn<crane::fn<
                      uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>(
                      [](crane::fn<uint64_t(uint64_t)> k) {
                        return [=, k = std::move(k)](uint64_t n) {
                          return k(n + 1);
                        };
                      })},
                  crane::fn<crane::fn<uint64_t(uint64_t)>(
                      crane::fn<uint64_t(uint64_t)>)>(
                      [](crane::fn<uint64_t(uint64_t)> k) { return k; }));
          return [=, _rg = std::move(_rg)](crane::fn<uint64_t(uint64_t)> _rg0_0) {
            return [=, _rg = _rg](uint64_t _rg1_0) {
              return _rg(_rg0_0, _rg1_0);
            };
          };
        }(),
        [](uint64_t n) { return n * 2; })(UINT64_C(3));
  }();
};
