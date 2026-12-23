#pragma once
/// @file
/// The combinators of the ITree library's categories at `ktree ioE` and at
/// `Fun`: `cat`, `case_`, `id_` and `loop`. Expected: `t_cat` prints "fg" and
/// answers 8, `t_case` prints "g" and answers 1, `t_id` prints nothing and
/// answers 5, `t_loop` prints "lll" and answers 7, `t_fun` is 8.

#include <concepts>
#include <crane_action.h>
#include <crane_itree.h>
#include <cstdint>
#include <iostream>
#include <utility>
#include <variant>

template <typename I>
concept Monad = requires {
  typename I::template m<crane::obj>;
  {
    I::template ret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
  {
    I::bind(std::declval<typename I::template m<crane::obj>>(),
            std::declval<
                crane::fn<typename I::template m<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
};

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`.
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Datatypes {
  template <typename A> static A id(A x);
};

struct Monad0 {
  template <Monad MonadI, typename T>
  static typename MonadI::template m<T> ret(const T &x);
};

template <typename M, typename A, typename B>
using Kleisli = crane::fn<crane::rebind_t<M, B>(A)>;

struct CategoryKleisli {
  template <Monad MonadI, typename A, typename B>
  static Kleisli<typename MonadI::template m<crane::obj>, A, B>
  pure(std::type_identity_t<crane::fn<B(A)>> f0);
};

struct ItreeCategoryCombinators {
  static uint64_t f(uint64_t n);
  static uint64_t g(uint64_t n);
  static uint64_t h(bool b);
  static Sum<uint64_t, uint64_t> step(const Sum<uint64_t, uint64_t> &p);
  static uint64_t t_cat();
  static uint64_t t_case();
  static uint64_t t_id();
  static uint64_t t_loop();
  static inline const uint64_t t_fun = []() {
    uint64_t x;
    uint64_t x0 = 3;
    x = x0 + 1;
    return x * 2;
  }();
};

template <typename A> A Datatypes::id(A x) { return x; }

template <Monad MonadI, typename T>
typename MonadI::template m<T> Monad0::ret(const T &x) {
  return MonadI::template ret<T>(x);
}

template <Monad MonadI, typename A, typename B>
Kleisli<typename MonadI::template m<crane::obj>, A, B>
CategoryKleisli::pure(std::type_identity_t<crane::fn<B(A)>> f0) {
  return [=, f0 = std::move(f0)](const A &x) {
    return MonadI::template ret<B>(f0(x));
  };
}
