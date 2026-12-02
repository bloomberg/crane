#pragma once
/// @file
/// A global named as a value at a slot that takes a parameter at a function
/// type grouped otherwise than the global's declaration: `twice sh h` at
/// `A := nat -> nat` makes the inner `twice` write its type argument curried,
/// `fn<fn<nat(nat)>(fn<nat(nat)>)>`, while `sh` declares its function parameter
/// flat. The eta adapter takes the parameter as the slot hands it and passes it
/// on regrouped. Expected: `d = 13`.

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct EtaGlobalCurriedSlotParam {
  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, A> &&
             std::is_invocable_r_v<A, F0 &, const A &>
  static A twice(F0 &&f, const A &x) {
    return f(f(x));
  }

  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t>
  static uint64_t h(F0 &&k, uint64_t n) {
    return k(n + 1);
  }

  template <typename F0, typename F1>
    requires std::is_invocable_r_v<uint64_t, F0 &,
                                   crane::fn<uint64_t(uint64_t)> &, uint64_t>
  static uint64_t sh(F0 &&g, F1 &&k, uint64_t n) {
    return g(k, n + 2);
  }

  static inline const uint64_t d = []() {
    return twice<crane::fn<uint64_t(uint64_t)>>(
        twice<crane::fn<
            crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>(
            [](
                crane::fn<crane::fn<uint64_t(uint64_t)>(
                    crane::fn<uint64_t(uint64_t)>)> _ec0) {
              return [=, _ec0 = std::move(_ec0)](
                  crane::fn<uint64_t(uint64_t)> _ec1) {
                return [=, _ec0 = _ec0, _ec1 = std::move(_ec1)](uint64_t _ec2) {
                  return sh(
                      [=, _ec0 = _ec0](crane::fn<uint64_t(uint64_t)> _rg0_0,
                                       uint64_t _rg0_1) {
                        return crane::apply2(_ec0, _rg0_0, _rg0_1);
                      },
                      _ec1,
                      _ec2);
                };
              };
            },
            [](crane::fn<uint64_t(uint64_t)> _ec0) {
              return [=, _ec0 = std::move(_ec0)](uint64_t _ec1) {
                return h(_ec0, _ec1);
              };
            }),
        [](uint64_t n) { return n; })(UINT64_C(3));
  }();
};
