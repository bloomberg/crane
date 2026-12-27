#pragma once
/// @file
/// `interp (case_ hl hr)` over a reified tree whose handlers return a concrete
/// result: `handled_left` is 1, `handled_right` is 2.
///
/// Fixed: the handlers are declared returning `ITree<T1>` at their erased
/// index, and their bodies built `itree_ret(UINT64_C(1))`, an
/// `ITree<uint64_t>`: the branch value is at the index its match refined
/// (`T1 = nat`), and C++ does not know the two are one type. The value is now
/// carried across with `crane_convert<T1>` where the position deduces its type
/// (`itree_ret(%a0)` keeps the instantiation it is given).

#include <concepts>
#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename I>
concept Functor = requires {
  typename I::template F<crane::obj>;
  {
    I::template fmap<crane::obj, crane::obj>(
        std::declval<crane::fn<crane::obj(crane::obj)>>(),
        std::declval<typename I::template F<crane::obj>>())
  } -> std::convertible_to<typename I::template F<crane::obj>>;
};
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

struct Functor0 {
  template <Functor FunctorI, typename A, typename B, typename F>
  static typename FunctorI::template F<B>
  fmap(F &&x, typename FunctorI::template F<A> x0);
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

struct Interp {
  /// An event handler `E ~> M` defines a monad morphism `itree E ~> M` for any
  /// monad `M` with a loop operator.
  template <MonadIter MonadIterI, Monad MonadI, Functor FunctorI, typename E,
            typename T, typename F>
  static typename MonadIterI::template M<T>
  interp(F &&h, const std::shared_ptr<ITree<T>> &x);
};

enum class AE { A0 };

struct CaseHandlerConcreteResult {
  static std::shared_ptr<ITree<uint64_t>> tl();
  static std::shared_ptr<ITree<uint64_t>> tr();

  template <typename T> static std::shared_ptr<ITree<T>> hl(AE) {
    return itree_ret([]() -> T {
      if constexpr (crane_convertible<T, const uint64_t &>) {
        return crane_convert<T>(UINT64_C(1));
      } else {
        throw std::logic_error("unreachable: impossible dependent match branch");
      }
    }());
  }

  template <typename T> static std::shared_ptr<ITree<T>> hr(AE) {
    return itree_ret([]() -> T {
      if constexpr (crane_convertible<T, const uint64_t &>) {
        return crane_convert<T>(UINT64_C(2));
      } else {
        throw std::logic_error("unreachable: impossible dependent match branch");
      }
    }());
  }

  static uint64_t result(uint64_t fuel,
                         const std::shared_ptr<ITree<uint64_t>> &t);
  static inline const uint64_t handled_left = result(
      10, Interp::interp<MonadIter_itree<crane::obj>, Monad_itree<crane::obj>,
                         Functor_itree<crane::obj>, Sum1<AE, AE, crane::obj>,
                         uint64_t>(
              []<typename T>(std::type_identity<T>, Sum1<AE, AE, T> x) {
                return itree_case(
                    [](const AE &a0) -> std::shared_ptr<ITree<crane::obj>> {
                      return hl<crane::obj>(crane_convert<AE>(a0));
                    },
                    [](const AE &a0) -> std::shared_ptr<ITree<crane::obj>> {
                      return hr<crane::obj>(crane_convert<AE>(a0));
                    })(std::move(x));
              },
              tl()));
  static inline const uint64_t handled_right = result(
      10, Interp::interp<MonadIter_itree<crane::obj>, Monad_itree<crane::obj>,
                         Functor_itree<crane::obj>, Sum1<AE, AE, crane::obj>,
                         uint64_t>(
              []<typename T>(std::type_identity<T>, Sum1<AE, AE, T> x) {
                return itree_case(
                    [](const AE &a0) -> std::shared_ptr<ITree<crane::obj>> {
                      return hl<crane::obj>(crane_convert<AE>(a0));
                    },
                    [](const AE &a0) -> std::shared_ptr<ITree<crane::obj>> {
                      return hr<crane::obj>(crane_convert<AE>(a0));
                    })(std::move(x));
              },
              tr()));
};

template <Functor FunctorI, typename A, typename B, typename F>
typename FunctorI::template F<B>
Functor0::fmap(F &&x, typename FunctorI::template F<A> x0) {
  return FunctorI::template fmap<A, B>(x, std::move(x0));
}

template <MonadIter MonadIterI, typename R, typename I, typename F>
typename MonadIterI::template M<R> Basics::iter(F &&x, const I &x0) {
  return MonadIterI::template iter<R, I>(x, x0);
}

template <MonadIter MonadIterI, Monad MonadI, Functor FunctorI, typename E,
          typename T, typename F>
typename MonadIterI::template M<T>
Interp::interp(F &&h, const std::shared_ptr<ITree<T>> &x) {
  return MonadIterI::template iter<T, std::shared_ptr<ITree<T>>>(
      [=](const std::shared_ptr<ITree<T>> &t)
          -> typename MonadIterI::template M<Sum<std::shared_ptr<ITree<T>>, T>> {
        itreeF_t<T> _cs = t->observe();
        if (std::holds_alternative<typename ITree<T>::Ret>(_cs)) {
          T r = std::get_if<typename ITree<T>::Ret>(&_cs)->value;
          return MonadI::template ret<Sum<std::shared_ptr<ITree<T>>, T>>(
              Sum<std::shared_ptr<ITree<T>>, T>::inr(std::move(r)));
        } else if (std::holds_alternative<typename ITree<T>::Tau>(_cs)) {
          auto t0 = std::get_if<typename ITree<T>::Tau>(&_cs)->next;
          return MonadI::template ret<Sum<std::shared_ptr<ITree<T>>, T>>(
              Sum<std::shared_ptr<ITree<T>>, T>::inl(std::move(t0)));
        } else {
          auto e = crane_event_as<E>(std::get_if<typename ITree<T>::Vis>(&_cs)
                                         ->effect);
          auto k = std::get_if<typename ITree<T>::Vis>(&_cs)->cont;
          return FunctorI::template fmap<crane::obj,
                                         Sum<std::shared_ptr<ITree<T>>, T>>(
              [=, k = std::move(k)](const auto &x0) {
                return Sum<std::shared_ptr<ITree<T>>, T>::inl(k(x0));
              },
              h(std::type_identity<crane::obj>{}, std::move(e)));
        }
      },
      x);
}
