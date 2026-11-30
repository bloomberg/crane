#pragma once
/// @file

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <stdexcept>
#include <utility>
#include <variant>

enum class Bool0;
template <typename A> struct Sig;
/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool0 { TRUE_, FALSE_ };

/// `(sig A P)`, or more suggestively `{x:A | P x}`, denotes the subset
/// of elements of the type `A` which satisfy the predicate `P`.
/// Similarly `(sig2 A P Q)`, or `{x:A | P x & Q x}`, denotes the subset
/// of elements of the type `A` which satisfy both `P` and `Q`.
template <typename A> struct Sig {
  // DATA
  A x;

  // ACCESSORS
  Sig<A> clone() const { return {x}; }

  template <typename CraneU> operator Sig<CraneU>() const {
    return {[&]() -> CraneU {
      if constexpr (crane_convertible<CraneU, const A &>) {
        return crane_convert<CraneU>(x);
      } else {
        throw std::logic_error("unreachable: inactive constructor field at "
                               "this instantiation");
      }
    }()};
  }

  // CREATORS
  static Sig<A> exist(A x) { return {std::move(x)}; }
};

struct RocqBug10757 {
  template <typename T1>
  static Sig<T1>
  iterate_func(std::type_identity_t<crane::fn<Bool0(T1, T1)>> beq,
               std::type_identity_t<crane::fn<T1(T1)>> f, const Sig<T1> &x) {
    // Precondition: (exists _ : le x (F x), forall z : A, le (F z) z -> le x z)
    T1 x0 = [&]() {
      const auto &[x1] = x;
      return x1;
    }();
    crane::fn<Sig<T1>(T1)> iterate0 = [=](const T1 &x1) {
      Sig<Sig<T1>> y = Sig<Sig<T1>>::exist(Sig<T1>::exist(x1));
      return iterate_func<T1>(beq, f, [&]() {
        auto &[x2] = y;
        return std::move(x2);
      }());
    };
    T1 x_ = f(x0);
    Bool0 filtered_var = beq(x0, x_);
    switch (filtered_var) {
    case Bool0::TRUE_: {
      return Sig<T1>::exist(std::move(x0));
    }
    case Bool0::FALSE_: {
      return iterate0(std::move(x_));
    }
    default:
      std::unreachable();
    }
  }

  template <typename T1, typename F0, typename F1>
  static Sig<T1> iterate(F0 &&beq, F1 &&f, const T1 &x) {
    return iterate_func<T1>(beq, f, Sig<T1>::exist(x));
  }
};
