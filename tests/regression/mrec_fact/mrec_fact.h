#pragma once
/// @file

#include "crane_fn.h"
#include "lazy.h"
#include <cstdint>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct Function {
  /// The identity function.
  static crane::obj Id_IFun(crane::obj e);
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

/// The identity morphism for the object `a : obj` is written `id_ a`.
template <typename Obj, typename C> using Id_ = crane::fn<C(Obj)>;
template <typename Obj, typename C> using ReSum = C;

struct CategoryOps {
  template <typename Obj, typename C>
  static C id_(const std::type_identity_t<Id_<Obj, C>> &id_0, const Obj &x);
  template <typename Obj, typename C>
  static C resum(const Obj &_x, const Obj &_x0, C reSum);
  /// The instance weights on `ReSum_inl` (8) and `ReSum_inr` (9) are so that,
  /// if you have a list `E +' E +' F` (associated to the right:
  /// `E +' (E +' F)`), then the first one will be picked for the inclusion
  /// `E -< E +' E +' F`.
  template <typename Obj, typename C>
  static ReSum<Obj, C> ReSum_id(const std::type_identity_t<Id_<Obj, C>> &id_0,
                                const Obj &a);
};

/// Sum of type constructors `Type -> Type`.
///
/// `sum1 : (Type -> Type) -> (Type -> Type) -> (Type -> Type)`.
template <typename E1, typename E2, typename X> struct Sum1 {
  // TYPES
  struct Inl1 {
    crane::rebind_t<E1, X> a0;
  };

  struct Inr1 {
    crane::rebind_t<E2, X> a0;
  };

  using variant_t = std::variant<Inl1, Inr1>;
  using crane_family_tag = void;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum1() {}

  explicit Sum1(Inl1 _v) : v_(std::move(_v)) {}

  explicit Sum1(Inr1 _v) : v_(std::move(_v)) {}

  template <typename U0, typename U1, typename U2>
    requires crane_convertible<E1, const U0 &> &&
             crane_convertible<E2, const U1 &>
  Sum1(const Sum1<U0, U1, U2> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Sum1<U0, U1, U2>::Inl1>(
                  _other.v())) {
            const auto &[a0] =
                std::get<typename Sum1<U0, U1, U2>::Inl1>(_other.v());
            return Inl1{[&]() -> E1 {
              if constexpr (crane_convertible<E1, const U0 &>) {
                return crane_convert<E1>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] =
                std::get<typename Sum1<U0, U1, U2>::Inr1>(_other.v());
            return Inr1{[&]() -> E2 {
              if constexpr (crane_convertible<E2, const U1 &>) {
                return crane_convert<E2>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Sum1<E1, E2, X> inl1(crane::rebind_t<E1, X> a0) {
    return Sum1<E1, E2, X>(Inl1{std::move(a0)});
  }

  static Sum1<E1, E2, X> inr1(crane::rebind_t<E2, X> a0) {
    return Sum1<E1, E2, X>(Inr1{std::move(a0)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// The name of the category.
template <typename E, typename F> using IFun = crane::fn<F(E)>;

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

  /// Atomic itrees triggering a single event.
  template <typename E, typename T>
  static Itree<E, T> trigger(crane::rebind_t<E, T> e) {
    return Itree<E, T>::go(ItreeF<E, T, Itree<E, T>>::visf(
        std::move(e),
        crane::fn<Itree<E, T>(crane::obj)>([](const crane::obj &x)
                                               -> Itree<E, T> {
          return Itree<E, T>::go(
              ItreeF<E, T, Itree<E, T>>::retf(crane_any_cast<T>(x)));
        })));
  }
};

struct Subevent {
  template <typename E, typename F, typename T>
  static crane::rebind_t<F, T>
  subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h,
           crane::rebind_t<E, T> x);
};

struct Recursion {
  /// Interpret an itree in the context of a mutually recursive definition (@p
  /// ctx).
  template <typename D, typename E, typename T, typename F>
  static Itree<E, T> interp_mrec(F &&ctx,
                                 const Itree<Sum1<D, E, crane::obj>, T> &i);
  /// Unfold a mutually recursive definition into separate trees, resolving the
  /// mutual references.
  template <typename D, typename E, typename T, typename F>
  static Itree<E, T> mrec(F &&ctx, crane::rebind_t<D, T> d);
};

/// Factorial through coq-itree's `mrec`: each recursive call is an event
/// `interp_mrec` answers by running the body again. `interp_mrec` passes `iter`
/// its step as a lambda, so it is the specialized interpreter that runs here.
struct MrecFact {
  struct call {
    // DATA
    uint64_t n;

    // ACCESSORS
    call clone() const { return {n}; }

    // CREATORS
    static call fact(uint64_t n) { return {n}; }
  };

  template <typename T>
  static Itree<Sum1<call, crane::obj, crane::obj>, T> body(const call &c) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto resum_id = crane::immortal(
        CategoryOps::ReSum_id<crane::obj, crane::fn<crane::obj(crane::obj)>>(
            [](crane::obj) {
              return crane_erase_global<Function::Id_IFun, crane::obj>();
            },
            crane::obj()));
    const auto &[n] = c;
    if (n == 0) {
      return Itree<Sum1<call, crane::obj, crane::obj>, T>::go(
          ItreeF<Sum1<call, crane::obj, crane::obj>, T,
                 Itree<Sum1<call, crane::obj, crane::obj>, T>>::retf(
              UINT64_C(1)));
    }
    uint64_t m = n - 1;
    return ITree::bind<Sum1<call, crane::obj, crane::obj>, uint64_t, uint64_t>(
        ITree::trigger<Sum1<call, crane::obj, crane::obj>, uint64_t>(
            Subevent::subevent<crane::obj, Sum1<call, crane::obj, crane::obj>,
                               uint64_t>(
                resum_id,
                Sum1<crane::obj, crane::obj, crane::obj>::inl1(call::fact(m)))),
        [=](uint64_t r) {
          return Itree<Sum1<call, crane::obj, crane::obj>, T>::go(
              ItreeF<Sum1<call, crane::obj, crane::obj>, T,
                     Itree<Sum1<call, crane::obj, crane::obj>, T>>::retf(n *
                                                                         r));
        });
  }

  static Itree<crane::obj, uint64_t> fact(uint64_t n);
};

template <typename Obj, typename C>
C CategoryOps::id_(const std::type_identity_t<Id_<Obj, C>> &id_0,
                   const Obj &x) {
  return id_0(x);
}

template <typename Obj, typename C>
C CategoryOps::resum(const Obj &, const Obj &, C reSum) {
  return reSum;
}

template <typename Obj, typename C>
ReSum<Obj, C>
CategoryOps::ReSum_id(const std::type_identity_t<Id_<Obj, C>> &id_0,
                      const Obj &a) {
  return id_<Obj, C>(id_0, a);
}

template <typename E, typename F, typename T>
crane::rebind_t<F, T>
Subevent::subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h,
                   crane::rebind_t<E, T> x) {
  return crane_any_cast<crane::rebind_t<F, T>>(CategoryOps::resum(
      crane::obj(), crane::obj(), std::move(h))(std::move(x)));
}

template <typename D, typename E, typename T, typename F>
Itree<E, T> Recursion::interp_mrec(F &&ctx,
                                   const Itree<Sum1<D, E, crane::obj>, T> &i) {
  auto &&_sv = i.observe();
  if (std::holds_alternative<
          typename ItreeF<Sum1<D, E, crane::obj>, T,
                          Itree<Sum1<D, E, crane::obj>, T>>::RetF>(_sv.v())) {
    const auto &[r] =
        std::get<typename ItreeF<Sum1<D, E, crane::obj>, T,
                                 Itree<Sum1<D, E, crane::obj>, T>>::RetF>(
            _sv.v());
    return Itree<E, T>::go(ItreeF<E, T, Itree<E, T>>::retf(r));
  } else if (
      std::holds_alternative<
          typename ItreeF<Sum1<D, E, crane::obj>, T,
                          Itree<Sum1<D, E, crane::obj>, T>>::TauF>(_sv.v())) {
    const auto &[t] =
        std::get<typename ItreeF<Sum1<D, E, crane::obj>, T,
                                 Itree<Sum1<D, E, crane::obj>, T>>::TauF>(
            _sv.v());
    return Itree<E, T>::lazy_([=]() mutable -> typename Itree<E, T>::Go {
      return {ItreeF<E, T, Itree<E, T>>::tauf(interp_mrec<D, E, T>(ctx, t))};
    });
  } else {
    const auto &[e0, k] = std::get<typename ItreeF<
        Sum1<D, E, crane::obj>, T, Itree<Sum1<D, E, crane::obj>, T>>::VisF>(
        _sv.v());
    auto step = [&]() {
      if (std::holds_alternative<typename Sum1<D, E, crane::obj>::Inl1>(e0.v())) {
        const auto &[d] =
            std::get<typename Sum1<D, E, crane::obj>::Inl1>(e0.v());
        return Itree<E, Sum<Itree<Sum1<D, E, crane::obj>, T>, T>>::lazy_([
            =, d = d, k = k]() mutable -> typename Itree<
            E,
            Sum<Itree<Sum1<D, E, crane::obj>, T>, T>>::Go {
          return {
              ItreeF<E, Sum<Itree<Sum1<D, E, crane::obj>, T>, T>,
                     Itree<E, Sum<Itree<Sum1<D, E, crane::obj>, T>, T>>>::retf(
                  Sum<Itree<Sum1<D, E, crane::obj>, T>, T>::inl(
                      ITree::bind<Sum1<D, E, crane::obj>, crane::obj, T>(
                          ctx(std::type_identity<crane::obj>{},
                              crane_any_cast<D>(d)),
                          k)))};
        });
      } else {
        const auto &[e] =
            std::get<typename Sum1<D, E, crane::obj>::Inr1>(e0.v());
        return Itree<E, Sum<Itree<Sum1<D, E, crane::obj>, T>, T>>::go(ItreeF<
            E, Sum<Itree<Sum1<D, E, crane::obj>, T>, T>,
            Itree<E, Sum<Itree<Sum1<D, E, crane::obj>, T>, T>>>::visf(
            e, crane::fn<Itree<E, Sum<Itree<Sum1<D, E, crane::obj>, T>, T>>(
                   crane::obj)>(
                   [=, k = k](const crane::obj &x)
                       -> Itree<E, Sum<Itree<Sum1<D, E, crane::obj>, T>, T>> {
                     return Itree<E,
                                  Sum<Itree<Sum1<D, E, crane::obj>, T>,
                                      T>>::lazy_(
                         [=, k = k]() mutable -> typename Itree<
                             E,
                             Sum<Itree<Sum1<D, E, crane::obj>, T>, T>>::Go {
                           return {ItreeF<
                               E, Sum<Itree<Sum1<D, E, crane::obj>, T>, T>,
                               Itree<E,
                                     Sum<Itree<Sum1<D, E, crane::obj>, T>,
                                         T>>>::retf(
                               Sum<Itree<Sum1<D, E, crane::obj>, T>, T>::inl(
                                   crane_call_erased(k, x)))};
                         });
                   })));
      }
    }();
    return ITree::bind<E, Sum<Itree<Sum1<D, E, crane::obj>, T>, T>, T>(
        step, [=](const auto &lr) -> Itree<E, T> {
          if (std::holds_alternative<
                  typename Sum<Itree<Sum1<D, E, crane::obj>, T>, T>::Inl>(
                  lr.v())) {
            const auto &[l] = std::get<
                typename Sum<Itree<Sum1<D, E, crane::obj>, T>, T>::Inl>(lr.v());
            return Itree<E, T>::lazy_(
                [=, ctx = ctx]() mutable -> typename Itree<E, T>::Go {
                  return {ItreeF<E, T, Itree<E, T>>::tauf(
                      interp_mrec<D, E, T>(ctx, l))};
                });
          } else {
            const auto &[r] = std::get<
                typename Sum<Itree<Sum1<D, E, crane::obj>, T>, T>::Inr>(lr.v());
            return Itree<E, T>::go(ItreeF<E, T, Itree<E, T>>::retf(r));
          }
        });
  }
}

template <typename D, typename E, typename T, typename F>
Itree<E, T> Recursion::mrec(F &&ctx, crane::rebind_t<D, T> d) {
  return interp_mrec<D, E, T>(ctx, ctx(std::type_identity<T>{}, std::move(d)));
}
