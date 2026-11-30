#pragma once
/// @file
/// `interp (case_ hl hr)` over a reified tree whose handlers return a
/// concrete result: `handled_left` is 1, `handled_right` is 2.
///
/// Fixed: the handlers are declared returning `ITree<T1>` at their erased
/// index, and their bodies built `itree_ret(UINT64_C(1))`, an
/// `ITree<uint64_t>`: the branch value is at the index its match refined
/// (`T1 = nat`), and C++ does not know the two are one type.  The value is
/// now carried across with `crane_convert<T1>` where the position deduces
/// its type (`itree_ret(%a0)` keeps the instantiation it is given).

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <concepts>
#include <crane_itree.h>
#include <cstdint>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename A, typename B> struct Sum;
enum class AE;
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

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`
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

  template <typename CraneU0, typename CraneU1>
  Sum(const Sum<CraneU0, CraneU1> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Sum<CraneU0, CraneU1>::Inl>(
                  _other.v())) {
            const auto &[a0] =
                std::get<typename Sum<CraneU0, CraneU1>::Inl>(_other.v());
            return Inl{[&]() -> A {
              if constexpr (crane_convertible<A, const CraneU0 &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] =
                std::get<typename Sum<CraneU0, CraneU1>::Inr>(_other.v());
            return Inr{[&]() -> B {
              if constexpr (crane_convertible<B, const CraneU1 &>) {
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
  /// @tparam _tcI0 instance of class Functor
  template <Functor _tcI0, typename T2, typename T3, typename F0>
  static typename _tcI0::template F<T3> fmap(F0 &&x,
                                             typename _tcI0::template F<T2> x0);
};

/// iter: A primitive for general recursion.
/// Iterate a function updating an accumulator `I`, until it produces
/// an output `R`.
template <typename I>
concept MonadIter = requires {
  typename I::template M<crane::obj>;
  {
    I::template iter<crane::obj, crane::obj>(std::declval<crane::fn<
        typename I::template M<Sum<crane::obj, crane::obj>>(crane::obj)>>(),
                                             std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
};

struct Basics {
  /// @tparam _tcI0 instance of class MonadIter
  template <MonadIter _tcI0, typename T2, typename T3, typename F0>
  static typename _tcI0::template M<T2> iter(F0 &&x, const T3 &x0);
};

struct Interp {
  /// An event handler `E ~> M` defines a monad morphism
  /// `itree E ~> M` for any monad `M` with a loop operator.
  ///
  /// @tparam _tcI0 instance of class MonadIter
  /// @tparam _tcI1 instance of class Monad
  /// @tparam _tcI2 instance of class Functor
  template <MonadIter _tcI0, Monad _tcI1, Functor _tcI2, typename T1,
            typename T3, typename F0>
  static typename _tcI0::template M<T3>
  interp(F0 &&h, const std::shared_ptr<ITree<T3>> &x0_);
};

enum class AE { A0 };

struct CaseHandlerConcreteResult {
  static std::shared_ptr<ITree<uint64_t>> tl();
  static std::shared_ptr<ITree<uint64_t>> tr();

  template <typename T1> static std::shared_ptr<ITree<T1>> hl(AE) {
    return itree_ret(crane_convert<T1>(UINT64_C(1)));
  }

  template <typename T1> static std::shared_ptr<ITree<T1>> hr(AE) {
    return itree_ret(crane_convert<T1>(UINT64_C(2)));
  }

  static uint64_t result(uint64_t fuel,
                         const std::shared_ptr<ITree<uint64_t>> &t);
  static inline const uint64_t handled_left = result(
      UINT64_C(10),
      Interp::template interp<
          MonadIter_itree<crane::obj>, Monad_itree<crane::obj>,
          Functor_itree<crane::obj>, Sum1<AE, AE, crane::obj>, uint64_t>(
          []<typename T>(std::type_identity<T>, Sum1<AE, AE, T> x0_) {
            return itree_case(
                [](const AE &a0) -> std::shared_ptr<ITree<crane::obj>> {
                  return hl<crane::obj>(crane_convert<AE>(a0));
                },
                [](const AE &a0) -> std::shared_ptr<ITree<crane::obj>> {
                  return hr<crane::obj>(crane_convert<AE>(a0));
                })(std::move(x0_));
          },
          tl()));
  static inline const uint64_t handled_right = result(
      UINT64_C(10),
      Interp::template interp<
          MonadIter_itree<crane::obj>, Monad_itree<crane::obj>,
          Functor_itree<crane::obj>, Sum1<AE, AE, crane::obj>, uint64_t>(
          []<typename T>(std::type_identity<T>, Sum1<AE, AE, T> x0_) {
            return itree_case(
                [](const AE &a0) -> std::shared_ptr<ITree<crane::obj>> {
                  return hl<crane::obj>(crane_convert<AE>(a0));
                },
                [](const AE &a0) -> std::shared_ptr<ITree<crane::obj>> {
                  return hr<crane::obj>(crane_convert<AE>(a0));
                })(std::move(x0_));
          },
          tr()));
};

template <Functor _tcI0, typename T2, typename T3, typename F0>
typename _tcI0::template F<T3>
Functor0::fmap(F0 &&x, typename _tcI0::template F<T2> x0) {
  return _tcI0::template fmap<T2, T3>(x, std::move(x0));
}

template <MonadIter _tcI0, typename T2, typename T3, typename F0>
typename _tcI0::template M<T2> Basics::iter(F0 &&x, const T3 &x0) {
  return _tcI0::template iter<T2, T3>(x, x0);
}

template <MonadIter _tcI0, Monad _tcI1, Functor _tcI2, typename T1, typename T3,
          typename F0>
typename _tcI0::template M<T3>
Interp::interp(F0 &&h, const std::shared_ptr<ITree<T3>> &x0_) {
  return _tcI0::template iter<T3, std::shared_ptr<ITree<T3>>>(
      [=](const std::shared_ptr<ITree<T3>> &t)
          -> typename _tcI0::template M<Sum<std::shared_ptr<ITree<T3>>, T3>> {
        auto _cs = t->observe();
        if (std::holds_alternative<typename ITree<T3>::Ret>(_cs)) {
          T3 r = std::get_if<typename ITree<T3>::Ret>(&_cs)->value;
          return _tcI1::template ret<Sum<std::shared_ptr<ITree<T3>>, T3>>(
              Sum<std::shared_ptr<ITree<T3>>, T3>::inr(std::move(r)));
        } else if (std::holds_alternative<typename ITree<T3>::Tau>(_cs)) {
          auto t0 = std::get_if<typename ITree<T3>::Tau>(&_cs)->next;
          return _tcI1::template ret<Sum<std::shared_ptr<ITree<T3>>, T3>>(
              Sum<std::shared_ptr<ITree<T3>>, T3>::inl(std::move(t0)));
        } else {
          auto e = crane_event_as<T1>(std::get_if<typename ITree<T3>::Vis>(&_cs)
                                          ->effect);
          auto k = std::get_if<typename ITree<T3>::Vis>(&_cs)->cont;
          return _tcI2::template fmap<crane::obj,
                                      Sum<std::shared_ptr<ITree<T3>>, T3>>(
              [=, k = std::move(k)](const auto &x) {
                return Sum<std::shared_ptr<ITree<T3>>, T3>::inl(k(x));
              },
              h(std::type_identity<crane::obj>{}, std::move(e)));
        }
      },
      x0_);
}
