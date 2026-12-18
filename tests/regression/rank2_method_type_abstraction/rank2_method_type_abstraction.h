#pragma once
/// @file
/// A definition whose body passes type abstractions (`fun X => nt5 X`), made a
/// method of the inductive its first parameter is (`ntc8`, a method of `box`,
/// once a second inductive is in the module). Fixed: the method head read the
/// body's annotations to find the type variables it names, the body type of
/// each abstraction among them, and lowered the abstraction's own variable,
/// `Bound 1` there, outside its generic lambda (CRANE_CHECK_IR: quantified
/// variable 1 reached a C++ type unbound). That variable is no variable of the
/// head.

#include "crane_fn.h"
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

    template <typename T1> T1 pt_rec(T1 pL) const {
      return this->template pt_rect<T1>(std::move(pL));
    }

    template <typename T1> T1 pt_rect(T1 pL) const { return pL; }
  };

  template <typename A> struct box {
    // DATA
    A a0;

    // ACCESSORS
    box<A> clone() const { return {a0}; }

    template <typename U>
      requires crane_convertible<U, const A &>
    operator box<U>() const {
      return {[&]() -> U {
        if constexpr (crane_convertible<U, const A &>) {
          return crane_convert<U>(a0);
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
                         const box<X> &x0) -> std::optional<X> {
            return x0.nt5();
          },
          []<typename X>(std::type_identity<X>,
                         std::optional<X> x0) -> std::optional<X> {
            return nt7<X>(std::move(x0));
          },
          *this);
    }

    std::optional<A> nt5() const {
      const auto &[x] = *this;
      return std::make_optional<A>(x);
    }

    template <typename T1, typename F> T1 box_rec(F &&box0) const {
      return this->template box_rect<T1>(box0);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    T1 box_rect(F &&box0) const {
      const auto &[a] = *this;
      return box0(a);
    }
  };

  template <typename F, typename G, typename H, typename X, typename I,
            typename J>
  static crane::rebind_t<H, X> compose_nt(I &&a, J &&b,
                                          crane::rebind_t<F, X> x) {
    return b(std::type_identity<X>{}, a(std::type_identity<X>{}, std::move(x)));
  }

  template <typename X> static std::optional<X> nt7(std::optional<X> a) {
    return a;
  }

  static inline const uint64_t t_1 = []() -> uint64_t {
    auto _cs = box<uint64_t>::box0(3).ntc8();
    if (_cs.has_value()) {
      const uint64_t &n = *_cs;
      return n;
    } else {
      return 0;
    }
  }();
};
