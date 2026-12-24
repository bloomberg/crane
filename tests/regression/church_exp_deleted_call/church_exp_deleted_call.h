#pragma once
/// @file
/// Church exponentiation, `c_exp a b := fun X => b (X -> X) (a X)`: a
/// quantified value instantiated at a function type and given a partial
/// instantiation (see rank2_instantiated_at_function). Found by Ephyra
/// (FZ_RANK2). Expected: compiles; `t_1 = 8`.

#include "fn.h"
#include "obj.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct ChurchExpDeletedCall {
  using church =
      crane::fn<crane::obj(crane::fn<crane::obj(crane::obj)>, crane::obj)>;

  template <typename X, typename F>
  static X c_of(uint64_t a, F &&f, const X &x) {
    return [](uint64_t _crane_n, auto _crane_f, auto _crane_seed) {
      X _crane_acc = std::move(_crane_seed);
      for (uint64_t _crane_i = 0; _crane_i < _crane_n; _crane_i++) {
        _crane_acc = _crane_f(std::move(_crane_acc));
      }
      return _crane_acc;
    }(a, f, x);
  }

  template <typename X, typename F, typename G, typename H>
  static X c_exp(F &&a, G &&b, H &&x, const X &x0) {
    return b(
        std::type_identity<crane::fn<X(X)>>{},
        [&]() {
          crane::fn<X(crane::fn<X(X)>, X)> _rg =
              crane::bind_front(a, std::type_identity<X>{});
          return [=, _rg = std::move(_rg)](crane::fn<X(X)> _rg0_0) {
            return [=, _rg = _rg](X _rg1_0) { return _rg(_rg0_0, _rg1_0); };
          };
        }(),
        x)(x0);
  }

  template <typename X, typename F> static X cn(F &&x, const X &x0) {
    return c_exp<X>(
        []<typename X0>(std::type_identity<X0>,
                        const std::type_identity_t<crane::fn<X0(X0)>> &x1,
                        const std::type_identity_t<X0> &x2) -> X0 {
          return c_of<X0>(2, x1, x2);
        },
        []<typename X0>(std::type_identity<X0>,
                        const std::type_identity_t<crane::fn<X0(X0)>> &x1,
                        const std::type_identity_t<X0> &x2) -> X0 {
          return c_of<X0>(3, x1, x2);
        },
        x,
        x0);
  }

  static inline const uint64_t t_1 =
      cn<uint64_t>([](uint64_t x) { return x + 1; }, 0);
};
