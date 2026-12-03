#pragma once
/// @file
/// Church exponentiation, `c_exp a b := fun X => b (X -> X) (a X)`: a
/// quantified value instantiated at a function type, `b (X -> X)`, and applied
/// to a partial instantiation `a X`. Expected: 8. Actual: "call to deleted
/// function call operator in type __bind_front_t\<...\>". Fails on main
/// 365a475ea too (differently). Found by Ephyra round 32 (FZ_RANK2).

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
    return std::bind_front(b, std::type_identity<crane::fn<X(X)>>{},
                           std::bind_front(a, std::type_identity<X>{}))(x, x0);
  }

  template <typename X, typename F> static X cn(F &&x, const X &x0) {
    return c_exp<X>(
        []<typename X>(std::type_identity<X>,
                       const std::type_identity_t<crane::fn<X(X)>> &x1,
                       const X &x2) -> X { return c_of<X>(2, x1, x2); },
        []<typename X>(std::type_identity<X>,
                       const std::type_identity_t<crane::fn<X(X)>> &x1,
                       const X &x2) -> X { return c_of<X>(3, x1, x2); },
        x,
        x0);
  }

  static inline const uint64_t t_1 =
      cn<uint64_t>([](uint64_t x) { return x + 1; }, 0);
};
