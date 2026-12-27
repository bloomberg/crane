#pragma once
/// @file
/// A reified tree interpreted by two handlers joined by `case_`: `trigger Rd`
/// at `cntE +' logE` is `trigger (subevent Rd)` at `ReSum_inl`, so the tree
/// must hold the event as `inl1 Rd`, and `t = 5`. The injection was read as the
/// identity, the tree held a bare `CntE`, and the interpreter, reading its
/// event at `Sum1<CntE, logE, _>`, aborted with `std::bad_any_cast`. Found by
/// Ephyra (FZ_RANK2).

#include <concepts>
#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <optional>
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

struct InterpCaseHandlerBadAnyCast {
  enum class CntE { TICK, RD };

  struct logE {
    // DATA
    uint64_t a0;

    // ACCESSORS
    logE clone() const { return {a0}; }

    // CREATORS
    static logE log(uint64_t a0) { return {a0}; }
  };

  struct voidE {
    voidE() = delete;
  };

  template <typename R>
  static std::optional<R> runv(uint64_t fuel,
                               const std::shared_ptr<ITree<R>> &t0) {
    if (fuel == 0) {
      return std::optional<R>();
    }
    uint64_t f = fuel - 1;
    itreeF_t<R> _cs = t0->observe();
    if (std::holds_alternative<typename ITree<R>::Ret>(_cs)) {
      R r = std::get_if<typename ITree<R>::Ret>(&_cs)->value;
      return std::make_optional<R>(std::move(r));
    } else if (std::holds_alternative<typename ITree<R>::Tau>(_cs)) {
      std::shared_ptr<ITree<R>> t_ =
          std::get_if<typename ITree<R>::Tau>(&_cs)->next;
      return runv<R>(f, t_);
    } else {
      auto _x = crane_event_as<crane::obj>(
          std::get_if<typename ITree<R>::Vis>(&_cs)->effect);
      auto _x0 = std::get_if<typename ITree<R>::Vis>(&_cs)->cont;
      throw std::logic_error("absurd case");
    }
  }

  static uint64_t obv(const std::shared_ptr<ITree<uint64_t>> &t0);

  template <typename T> static std::shared_ptr<ITree<T>> hc(CntE e) {
    switch (e) {
    case CntE::TICK: {
      return itree_ret([]() -> T {
        if constexpr (crane_convertible<T, const std::monostate &>) {
          return crane_convert<T>(std::monostate{});
        } else {
          throw std::logic_error("unreachable: impossible dependent match "
                                 "branch");
        }
      }());
    }
    case CntE::RD: {
      return itree_ret([]() -> T {
        if constexpr (crane_convertible<T, const uint64_t &>) {
          return crane_convert<T>(UINT64_C(4));
        } else {
          throw std::logic_error("unreachable: impossible dependent match "
                                 "branch");
        }
      }());
    }
    default:
      std::unreachable();
    }
  }

  template <typename T> static std::shared_ptr<ITree<T>> hl(const logE &) {
    return itree_ret([]() -> T {
      if constexpr (crane_convertible<T, const std::monostate &>) {
        return crane_convert<T>(std::monostate{});
      } else {
        throw std::logic_error("unreachable: impossible dependent match branch");
      }
    }());
  }

  template <typename T>
  static std::shared_ptr<ITree<T>> hp(Sum1<CntE, logE, T> x) {
    return itree_case(
        [](const CntE &a0) -> std::shared_ptr<ITree<crane::obj>> {
          return hc<crane::obj>(crane_convert<CntE>(a0));
        },
        [](const logE &a0) -> std::shared_ptr<ITree<crane::obj>> {
          return hl<crane::obj>(crane_convert<logE>(a0));
        })(std::move(x));
  }

  static inline const uint64_t t = obv(Interp::interp<
      MonadIter_itree<voidE>, Monad_itree<voidE>, Functor_itree<voidE>,
      Sum1<CntE, logE, crane::obj>, uint64_t>(
      []<typename T>(std::type_identity<T>,
                     Sum1<CntE, logE, T> x) -> std::shared_ptr<ITree<T>> {
        return hp<T>(std::move(x));
      },
      itree_bind(itree_trigger(sum1_inl(CntE::RD)),
                 [](uint64_t x) { return itree_ret(x + 1); })));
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
      [=](const std::shared_ptr<ITree<T>> &t0)
          -> typename MonadIterI::template M<Sum<std::shared_ptr<ITree<T>>, T>> {
        itreeF_t<T> _cs = t0->observe();
        if (std::holds_alternative<typename ITree<T>::Ret>(_cs)) {
          T r = std::get_if<typename ITree<T>::Ret>(&_cs)->value;
          return MonadI::template ret<Sum<std::shared_ptr<ITree<T>>, T>>(
              Sum<std::shared_ptr<ITree<T>>, T>::inr(std::move(r)));
        } else if (std::holds_alternative<typename ITree<T>::Tau>(_cs)) {
          auto t1 = std::get_if<typename ITree<T>::Tau>(&_cs)->next;
          return MonadI::template ret<Sum<std::shared_ptr<ITree<T>>, T>>(
              Sum<std::shared_ptr<ITree<T>>, T>::inl(std::move(t1)));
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
