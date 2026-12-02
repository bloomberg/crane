#pragma once
/// @file

#include "fn.h"
#include <utility>
#include <variant>

/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool_ { TRUE_, FALSE_ };

/// `(sig A P)`, or more suggestively `{x:A | P x}`, denotes the subset of
/// elements of the type `A` which satisfy the predicate `P`. Similarly
/// `(sig2 A P Q)`, or `{x:A | P x & Q x}`, denotes the subset of elements of
/// the type `A` which satisfy both `P` and `Q`.
template <typename A> struct Sig {
  // DATA
  A x;

  // ACCESSORS
  Sig<A> clone() const { return {x}; }

  // CREATORS
  static Sig<A> exist(A x) { return {std::move(x)}; }
};

struct RocqBug10757 {
  template <typename A>
  static Sig<A> iterate_func(std::type_identity_t<crane::fn<Bool_(A, A)>> beq,
                             std::type_identity_t<crane::fn<A(A)>> f,
                             const Sig<A> &x) {
    // Precondition: (exists _ : le x (F x), forall z : A, le (F z) z -> le x z)
    A x0 = [&]() {
      const auto &[a] = x;
      return a;
    }();
    crane::fn<Sig<A>(A)> iterate0 = [=](const A &x1) {
      Sig<Sig<A>> y = Sig<Sig<A>>::exist(Sig<A>::exist(x1));
      return iterate_func<A>(beq, f, [&]() {
        auto &[a] = y;
        return std::move(a);
      }());
    };
    A x_ = f(x0);
    Bool_ filtered_var = beq(x0, x_);
    switch (filtered_var) {
    case Bool_::TRUE_: {
      return Sig<A>::exist(std::move(x0));
    }
    case Bool_::FALSE_: {
      return iterate0(std::move(x_));
    }
    default:
      std::unreachable();
    }
  }

  template <typename A, typename F0, typename F1>
  static Sig<A> iterate(F0 &&beq, F1 &&f, const A &x) {
    return iterate_func<A>(beq, f, Sig<A>::exist(x));
  }
};
