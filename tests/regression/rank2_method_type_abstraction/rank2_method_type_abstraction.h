#pragma once
/// @file
/// A definition whose body passes type abstractions (`fun X => nt5 X`),
/// made a method of the inductive its first parameter is (`ntc8`, a method
/// of `box`, once a second inductive is in the module).  Fixed: the method
/// head read the body's annotations to find the type variables it names,
/// the body type of each abstraction among them, and lowered the
/// abstraction's own variable, `Bound 1` there, outside its generic
/// lambda (CRANE_CHECK_IR: quantified variable 1 reached a C++ type
/// unbound).  That variable is no variable of the head.

#include "crane_fn.h"
#include "obj.h"
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct Rank2MethodTypeAbstraction {
  template <typename A> struct pt {
    // ACCESSORS
    pt<A> clone() const { return {}; }

    // CREATORS
    static pt<A> pl() { return {}; }

    template <typename T1> T1 pt_rec(T1 f) const {
      return this->template pt_rect<T1>(std::move(f));
    }

    template <typename T1> T1 pt_rect(T1 f) const { return f; }
  };

  template <typename A> struct box {
    // DATA
    A a0;

    // ACCESSORS
    box<A> clone() const { return {a0}; }

    template <typename CraneU> operator box<CraneU>() const {
      return {[&]() -> CraneU {
        if constexpr (crane_convertible<CraneU, const A &>) {
          return crane_convert<CraneU>(a0);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }

    // CREATORS
    static box<A> box0(A a0) { return {std::move(a0)}; }

    std::optional<A> ntc8() const {
      return compose_nt<box<crane::obj>, std::optional<crane::obj>,
                        std::optional<crane::obj>, A>(
          []<typename X>(std::type_identity<X>,
                         const box<X> &x0_) -> std::optional<X> {
            return x0_.nt5();
          },
          []<typename X>(std::type_identity<X>,
                         std::optional<X> x0_) -> std::optional<X> {
            return nt7<X>(std::move(x0_));
          },
          *this);
    }

    std::optional<A> nt5() const {
      const auto &[a0] = *this;
      return std::make_optional<A>(a0);
    }

    template <typename T1, typename F0> T1 box_rec(F0 &&f) const {
      return this->template box_rect<T1>(f);
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const A &>
    T1 box_rect(F0 &&f) const {
      const auto &[a0] = *this;
      return f(a0);
    }
  };

  template <typename T1, typename T2, typename T3, typename T4, typename F0,
            typename F1>
  static crane::rebind_t<T3, T4> compose_nt(F0 &&a, F1 &&b,
                                            crane::rebind_t<T1, T4> x) {
    return b(std::type_identity<T4>{},
             a(std::type_identity<T4>{}, std::move(x)));
  }

  template <typename T1> static std::optional<T1> nt7(std::optional<T1> a) {
    return a;
  }

  static inline const uint64_t t_1 = []() -> uint64_t {
    auto _cs = box<uint64_t>::box0(UINT64_C(3)).ntc8();
    if (_cs.has_value()) {
      const uint64_t &n = *_cs;
      return n;
    } else {
      return 0;
    }
  }();
};
