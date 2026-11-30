#pragma once
/// @file
/// Church exponentiation, `c_exp a b := fun X => b (X -> X) (a X)`: a
/// quantified value instantiated at a function type, `b (X -> X)`, and
/// applied to a partial instantiation `a X`.  Expected: 8.  Actual: "call
/// to deleted function call operator in type __bind_front_t\<...\>".  Fails
/// on main 365a475ea too (differently).  Found by Ephyra round 32
/// (FZ_RANK2).

#include "fn.h"
#include "obj.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct ChurchExpDeletedCall {
  using church =
      crane::fn<crane::obj(crane::fn<crane::obj(crane::obj)>, crane::obj)>;

  template <typename T1, typename F1>
  static T1 c_of(uint64_t x0_, F1 &&x1_, const T1 &x2_) {
    return [](uint64_t _crane_n, auto _crane_f, auto _crane_seed) {
      T1 _crane_acc = std::move(_crane_seed);
      for (uint64_t _crane_i = 0; _crane_i < _crane_n; _crane_i++) {
        _crane_acc = _crane_f(std::move(_crane_acc));
      }
      return _crane_acc;
    }(x0_, x1_, x2_);
  }

  template <typename T1, typename F0, typename F1, typename F2>
  static T1 c_exp(F0 &&a, F1 &&b, F2 &&x0_, const T1 &x1_) {
    return std::bind_front(b, std::type_identity<crane::fn<T1(T1)>>{},
                           std::bind_front(a, std::type_identity<T1>{}))(x0_,
                                                                         x1_);
  }

  template <typename T1, typename F0> static T1 cn(F0 &&x, const T1 &x0) {
    return c_exp<T1>(
        []<typename X>(std::type_identity<X>,
                       const std::type_identity_t<crane::fn<X(X)>> &x0_,
                       const X &x1_) -> X {
          return c_of<X>(UINT64_C(2), x0_, x1_);
        },
        []<typename X>(std::type_identity<X>,
                       const std::type_identity_t<crane::fn<X(X)>> &x0_,
                       const X &x1_) -> X {
          return c_of<X>(UINT64_C(3), x0_, x1_);
        },
        x,
        x0);
  }

  static inline const uint64_t t_1 =
      cn<uint64_t>([](uint64_t x) { return (x + 1); }, UINT64_C(0));
};
