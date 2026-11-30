#pragma once
/// @file

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <crane_itree.h>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct Nat;
template <typename A, typename B> struct Sum;
enum class AE;
enum class BE;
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

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O.
/// Numbers in nat can be denoted using a decimal notation;
/// e.g. `3%nat` abbreviates `S (S (S O))`
struct Nat {
  // TYPES
  struct O {};

  struct S {
    std::shared_ptr<Nat> a0;
  };

  using variant_t = std::variant<O, S>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Nat() {}

  explicit Nat(O _v) : v_(_v) {}

  explicit Nat(S _v) : v_(std::move(_v)) {}

  static Nat o() { return Nat(O{}); }

  static Nat s(crane::shared_child_slot<Nat> a0) { return Nat(S{a0.take()}); }

  // MANIPULATORS
  ~Nat() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
      if (auto *_alt = std::get_if<S>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Nat> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Nat(const Nat &) = default;
  Nat &operator=(const Nat &) = default;
  Nat(Nat &&) = default;
  Nat &operator=(Nat &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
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
  interp(F0 &&h0, const std::shared_ptr<ITree<T3>> &x0_);
};

enum class AE { A0 };
enum class BE { B0 };
template <typename x> using Eff = Sum1<AE, BE, x>;

template <typename T1> std::shared_ptr<ITree<T1>> e_trigger(AE e) {
  return itree_trigger(e);
}

template <typename T1> std::shared_ptr<ITree<T1>> b_trigger(BE e) {
  return itree_trigger(e);
}

template <typename T1> std::shared_ptr<ITree<T1>> h(Sum1<AE, BE, T1> x) {
  return itree_case(
      [](const AE &a0) -> std::shared_ptr<ITree<crane::obj>> {
        return e_trigger<crane::obj>(crane_convert<AE>(a0));
      },
      [](const BE &a0) -> std::shared_ptr<ITree<crane::obj>> {
        return b_trigger<crane::obj>(crane_convert<BE>(a0));
      })(std::move(x));
}

struct HandlerCaseHasNoName {
  static std::shared_ptr<ITree<Nat>> use(const Nat &n);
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
Interp::interp(F0 &&h0, const std::shared_ptr<ITree<T3>> &x0_) {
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
              h0(std::type_identity<crane::obj>{}, std::move(e)));
        }
      },
      x0_);
}
