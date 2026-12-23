#pragma once
/// @file
/// Functions over any monad, and over any with an `iter`, are called at
/// `itree ioE` with the ITree library's own instances, `Monad_itree` and
/// `MonadIter_itree`. In the erased mode those are dictionaries of suspended
/// actions (theories/cpp/crane_action.h): an action passed is performed each
/// time the function runs it. Expected: `t` prints "aab" and answers 5, `u`
/// prints "ccc" and answers 9.

#include "crane_fn.h"
#include <concepts>
#include <crane_action.h>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename I>
concept Monad = requires {
  typename I::template m<crane::obj>;
  {
    I::template ret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
  {
    I::template bind<crane::obj, crane::obj>(
        std::declval<typename I::template m<crane::obj>>(),
        std::declval<crane::fn<typename I::template m<crane::obj>(crane::obj)>>())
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

  template <typename U0, typename U1>
  Sum(const Sum<U0, U1> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Sum<U0, U1>::Inl>(_other.v())) {
            const auto &[a0] = std::get<typename Sum<U0, U1>::Inl>(_other.v());
            return Inl{[&]() -> A {
              if constexpr (crane_convertible<A, const U0 &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] = std::get<typename Sum<U0, U1>::Inr>(_other.v());
            return Inr{[&]() -> B {
              if constexpr (crane_convertible<B, const U1 &>) {
                return crane_convert<B>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Monad0 {
  template <Monad MonadI, typename T>
  static typename MonadI::template m<T> ret(const T &x);
  template <Monad MonadI, typename T, typename U, typename F>
  static typename MonadI::template m<U> bind(typename MonadI::template m<T> x,
                                             F &&x0);
};

/// `iter`: A primitive for general recursion. Iterate a function updating an
/// accumulator `I`, until it produces an output `R`.
template <typename I>
concept MonadIter = requires {
  typename I::template M<crane::obj>;
  {
    I::template iter<crane::obj, crane::obj>(
        std::declval<crane::fn<
            typename I::template M<Sum<crane::obj, crane::obj>>(crane::obj)>>(),
        std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
};

struct Basics {
  template <MonadIter MonadIterI, typename R, typename I, typename F>
  static typename MonadIterI::template M<R> iter(F &&x, const I &x0);
};

struct MonadGenericAtItree {
  template <Monad MonadI>
  static typename MonadI::template m<uint64_t>
  twice(typename MonadI::template m<std::monostate> a,
        typename MonadI::template m<uint64_t> b) {
    return MonadI::template bind<std::monostate, uint64_t>(
        a, [=, b = std::move(b)](std::monostate) {
          return MonadI::template bind<std::monostate, uint64_t>(
              a, [=, b = b](std::monostate) {
                return MonadI::template bind<uint64_t, uint64_t>(
                    b, [](uint64_t n) {
                      return MonadI::template ret<uint64_t>(n + 1);
                    });
              });
        });
  }

  template <MonadIter MonadIterI, Monad MonadI>
  static typename MonadIterI::template M<uint64_t>
  count(typename MonadIterI::template M<std::monostate> a, uint64_t n) {
    return MonadIterI::template iter<uint64_t, uint64_t>(
        [=, a = std::move(a)](uint64_t n0) {
          return MonadI::template bind<std::monostate, Sum<uint64_t, uint64_t>>(
              a, [=](std::monostate) {
                return MonadI::template ret<Sum<uint64_t, uint64_t>>(
                    [&]() -> Sum<uint64_t, uint64_t> {
                      if (n0 == 0) {
                        return Sum<uint64_t, uint64_t>::inr(9);
                      }
                      uint64_t k = n0 - 1;
                      return Sum<uint64_t, uint64_t>::inl(k);
                    }());
              });
        },
        n);
  }

  static uint64_t t();
  static uint64_t u();
};

template <Monad MonadI, typename T>
typename MonadI::template m<T> Monad0::ret(const T &x) {
  return MonadI::template ret<T>(x);
}

template <Monad MonadI, typename T, typename U, typename F>
typename MonadI::template m<U> Monad0::bind(typename MonadI::template m<T> x,
                                            F &&x0) {
  return MonadI::template bind<T, U>(std::move(x), x0);
}

template <MonadIter MonadIterI, typename R, typename I, typename F>
typename MonadIterI::template M<R> Basics::iter(F &&x, const I &x0) {
  return MonadIterI::template iter<R, I>(x, x0);
}
