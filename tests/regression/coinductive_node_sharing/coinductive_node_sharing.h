#pragma once
/// @file

#include "crane_fn.h"
#include "lazy.h"
#include <cstdint>
#include <stdexcept>
#include <utility>
#include <variant>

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
    requires crane_convertible<A, const U0 &> &&
             crane_convertible<B, const U1 &>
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

/// The type `itree` is defined as the final coalgebra ("greatest fixed point")
/// of the functor `itreeF`.
template <typename E, typename R, typename itree> struct ItreeF {
  // TYPES
  struct RetF {
    R r;
  };

  struct TauF {
    itree t;
  };

  struct VisF {
    E x;
    crane::fn<itree(crane::obj)> e;
  };

  using variant_t = std::variant<RetF, TauF, VisF>;
  using crane_family_tag = void;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  ItreeF() {}

  explicit ItreeF(RetF _v) : v_(std::move(_v)) {}

  explicit ItreeF(TauF _v) : v_(std::move(_v)) {}

  explicit ItreeF(VisF _v) : v_(std::move(_v)) {}

  template <typename U0, typename U1, typename U2>
    requires crane_convertible<E, const U0 &> &&
             crane_convertible<R, const U1 &> &&
             crane_convertible<itree, const U2 &>
  ItreeF(const ItreeF<U0, U1, U2> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename ItreeF<U0, U1, U2>::RetF>(
                  _other.v())) {
            const auto &[r] =
                std::get<typename ItreeF<U0, U1, U2>::RetF>(_other.v());
            return RetF{[&]() -> R {
              if constexpr (crane_convertible<R, const U1 &>) {
                return crane_convert<R>(r);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else if (std::holds_alternative<typename ItreeF<U0, U1, U2>::TauF>(
                         _other.v())) {
            const auto &[t] =
                std::get<typename ItreeF<U0, U1, U2>::TauF>(_other.v());
            return TauF{[&]() -> itree {
              if constexpr (crane_convertible<itree, const U2 &>) {
                return crane_convert<itree>(t);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[x, e] =
                std::get<typename ItreeF<U0, U1, U2>::VisF>(_other.v());
            return VisF{
                [&]() -> E {
                  if constexpr (crane_convertible<E, const U0 &>) {
                    return crane_convert<E>(x);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                crane_convert<crane::fn<itree(crane::obj)>>(e)};
          }
        }()) {}

  static ItreeF<E, R, itree> retf(R r) {
    return ItreeF<E, R, itree>(RetF{std::move(r)});
  }

  static ItreeF<E, R, itree> tauf(itree t) {
    return ItreeF<E, R, itree>(TauF{std::move(t)});
  }

  static ItreeF<E, R, itree> visf(E x, crane::fn<itree(crane::obj)> e) {
    return ItreeF<E, R, itree>(VisF{std::move(x), std::move(e)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// We define non-recursive types such as `itreeF` using the `Variant` command.
/// The main practical difference from `Inductive` is that `Variant` does not
/// generate any induction schemes (which are unnecessary).
template <typename E, typename R> struct Itree {
  // TYPES
  template <typename S0 = Itree<E, R>> struct Go_ {
    ItreeF<E, R, S0> _observe;
  };

  using Go = Go_<>;
  using variant_t = std::variant<Go>;
  using crane_family_tag = void;

private:
  // DATA
  crane::lazy<variant_t> lazy_v_;

public:
  // CREATORS
  Itree() {}

  explicit Itree(Go _v)
      : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

  template <typename U0, typename U1>
    requires crane_convertible<E, const U0 &> &&
             crane_convertible<R, const U1 &>
  Itree(const Itree<U0, U1> &_other)
      : lazy_v_(
                 crane::lazy<variant_t>::converted_from(
                     _other.lazy_cell(), [=]() -> variant_t {
                       const auto &[_observe] =
                           std::get<typename Itree<U0, U1>::Go>(_other.v());
                       return Go{
                           crane_convert<ItreeF<E, R, Itree<E, R>>>(_observe)};
                     })) {}

  explicit Itree(crane::fn<variant_t()> _thunk)
      : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

  static Itree<E, R> go(ItreeF<E, R, Itree<E, R>> _observe) {
    return Itree<E, R>(crane::lazy<variant_t>(
        std::in_place, std::in_place_index<0>, std::move(_observe)));
  }

  explicit Itree(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

  template <typename F> static Itree<E, R> lazy_(F &&thunk) {
    return Itree<E, R>(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
  }

  // ACCESSORS
  const variant_t &v() const { return lazy_v_.force(); }

  const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }

  /// We wrap the primitive projection `observe_` in a function `observe`.
  const ItreeF<E, R, Itree<E, R>> &observe() const & {
    const auto &[observe_] = std::get<Go>(this->v());
    return observe_;
  }

  /// We wrap the primitive projection `observe_` in a function `observe`.
  ItreeF<E, R, Itree<E, R>> observe() const && {
    const auto &[observe_] = std::get<Go>(this->v());
    return observe_;
  }
};

/// These are meant to be imported qualified, e.g., `ITree::bind`,
/// `ITree::trigger`, to avoid ambiguity with identifiers of the same name (some
/// of which are overloaded generalizations of these).
struct ITree {
  /// `ITree::bind`: monadic composition, tree substitution, sequencing of
  /// computations. `bind t k` is also denoted by `t >>= k` and using
  /// "do-notation" `x <- t ;; k x`.
  template <typename E, typename T, typename U>
  static Itree<E, U> subst(std::type_identity_t<crane::fn<Itree<E, U>(T)>> k,
                           const Itree<E, T> &u) {
    auto &&_sv = u.observe();
    if (std::holds_alternative<typename ItreeF<E, T, Itree<E, T>>::RetF>(
            _sv.v())) {
      const auto &[r] =
          std::get<typename ItreeF<E, T, Itree<E, T>>::RetF>(_sv.v());
      return k(r);
    } else if (std::holds_alternative<typename ItreeF<E, T, Itree<E, T>>::TauF>(
                   _sv.v())) {
      const auto &[t] =
          std::get<typename ItreeF<E, T, Itree<E, T>>::TauF>(_sv.v());
      return Itree<E, U>::lazy_(
          [=, k = std::move(k)]() mutable -> typename Itree<E, U>::Go {
            return {ItreeF<E, U, Itree<E, U>>::tauf(
                subst<E, T, U>(std::move(k), t))};
          });
    } else {
      const auto &[e, h] =
          std::get<typename ItreeF<E, T, Itree<E, T>>::VisF>(_sv.v());
      return Itree<E, U>::go(ItreeF<E, U, Itree<E, U>>::visf(
          e, crane::fn<Itree<E, U>(crane::obj)>([=, h = h, k = std::move(k)](
                 const crane::obj &x) -> Itree<E, U> {
               return subst<E, T, U>(k, crane_call_erased(h, x));
             })));
    }
  }

  template <typename E, typename T, typename U>
  static Itree<E, U> bind(const Itree<E, T> &u,
                          std::type_identity_t<crane::fn<Itree<E, U>(T)>> k) {
    return subst<E, T, U>(std::move(k), u);
  }

  template <typename E, typename R, typename I>
  static Itree<E, R>
  iter(const std::type_identity_t<crane::fn<Itree<E, Sum<I, R>>(I)>> &step,
       const I &i) {
    return bind<E, Sum<I, R>, R>(
        step(i), [=, step = step](const Sum<I, R> &lr) -> Itree<E, R> {
          if (std::holds_alternative<typename Sum<I, R>::Inl>(lr.v())) {
            const auto &[l] = std::get<typename Sum<I, R>::Inl>(lr.v());
            return Itree<E, R>::lazy_(
                [=, l = l, step = step]() mutable -> typename Itree<E, R>::Go {
                  return {
                      ItreeF<E, R, Itree<E, R>>::tauf(iter<E, R, I>(step, l))};
                });
          } else {
            const auto &[r] = std::get<typename Sum<I, R>::Inr>(lr.v());
            return Itree<E, R>::go(ItreeF<E, R, Itree<E, R>>::retf(r));
          }
        });
  }
};

/// A coinductive value is one heap node, shared by every copy. An `ITree.iter`
/// loop suspends every step as a thunk that delegates to the next step's tree;
/// forcing follows those delegations without copying trees, and retargets them,
/// so walking the loop is linear in its length. The t.cpp walks 300000 steps,
/// keeps the first node alive while it does so the whole forced chain is in
/// memory at once, and then drops it: releasing the chain must not recurse once
/// per step.
struct CoinductiveNodeSharing {
  struct voidE {
    voidE() = delete;
  };

  static Itree<voidE, uint64_t> count_to(uint64_t k);
};
