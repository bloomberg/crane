#pragma once
/// @file
/// `translate inr1` point-free between aliases of `itree` at sums of families
/// -- Vellvm's `withCall : MCFGtop ~> CFGtop := translate inr1`. The source
/// family is erased in `translate`'s type arguments; the tree being translated
/// names it, through the alias.

#include "crane_fn.h"
#include "lazy.h"
#include <cstdint>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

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

struct Interp {
  /// A plain event morphism `E ~> F` defines an itree morphism
  /// `itree E ~> itree F`.
  template <typename E, typename F, typename R, typename G>
  static Itree<F, R>
  translateF(G &&h,
             std::type_identity_t<crane::fn<Itree<F, R>(Itree<E, R>)>> rec,
             const ItreeF<E, R, Itree<E, R>> &t);
  template <typename E, typename F, typename T, typename G>
  static Itree<F, T> translate(G &&h, const Itree<E, T> &t);
};

struct TranslateAliasSource {
  enum class AE { A };
  enum class BE { B };
  enum class CE { C };
  template <typename X> using SrcE = Sum1<AE, BE, X>;
  template <typename X> using DstE = Sum1<CE, SrcE<crane::obj>, X>;
  template <typename R> using SrcTop = Itree<SrcE<crane::obj>, R>;
  template <typename R> using DstTop = Itree<DstE<crane::obj>, R>;

  template <typename T>
  static DstTop<T> lift(const Itree<Sum1<AE, BE, crane::obj>, T> &x) {
    return Interp::translate<SrcE<crane::obj>, DstE<crane::obj>, T>(
        []<typename X>(std::type_identity<X>, const SrcE<X> &x0) {
          return Sum1<CE, SrcE<crane::obj>, X>::inr1(x0);
        },
        x);
  }

  static inline const SrcTop<uint64_t> prog = []() {
    return Itree<Sum1<AE, BE, crane::obj>, uint64_t>::go(ItreeF<
        Sum1<AE, BE, crane::obj>, uint64_t,
        Itree<Sum1<AE, BE, crane::obj>, uint64_t>>::tauf(Itree<
        Sum1<AE, BE, crane::obj>, uint64_t>::go(ItreeF<
        Sum1<AE, BE, crane::obj>, uint64_t,
        Itree<Sum1<AE, BE, crane::obj>, uint64_t>>::visf(
        Sum1<AE, BE, AE>::inl1(AE::A),
        crane::fn<Itree<Sum1<AE, BE, crane::obj>, uint64_t>(crane::obj)>([](
            const crane::obj &x) -> Itree<Sum1<AE, BE, crane::obj>, uint64_t> {
          return Itree<Sum1<AE, BE, crane::obj>, uint64_t>::lazy_(
              [=]() mutable -> Itree<Sum1<AE, BE, crane::obj>, uint64_t>::Go {
                return {ItreeF<Sum1<AE, BE, crane::obj>, uint64_t,
                               Itree<Sum1<AE, BE, crane::obj>, uint64_t>>::retf(
                    crane::any_cast<uint64_t>(x) + UINT64_C(1))};
              });
        })))));
  }();
  static uint64_t
  run(uint64_t fuel,
      const Itree<Sum1<CE, Sum1<AE, BE, crane::obj>, crane::obj>, uint64_t> &t);
  static inline const uint64_t result = run(10, lift<uint64_t>(prog));
};

template <typename E, typename F, typename R, typename G>
Itree<F, R> Interp::translateF(
    G &&h, std::type_identity_t<crane::fn<Itree<F, R>(Itree<E, R>)>> rec,
    const ItreeF<E, R, Itree<E, R>> &t) {
  if (std::holds_alternative<typename ItreeF<E, R, Itree<E, R>>::RetF>(t.v())) {
    const auto &[x] = std::get<typename ItreeF<E, R, Itree<E, R>>::RetF>(t.v());
    return Itree<F, R>::go(ItreeF<F, R, Itree<F, R>>::retf(x));
  } else if (std::holds_alternative<typename ItreeF<E, R, Itree<E, R>>::TauF>(
                 t.v())) {
    const auto &[t0] =
        std::get<typename ItreeF<E, R, Itree<E, R>>::TauF>(t.v());
    return Itree<F, R>::lazy_(
        [=, rec = std::move(rec)]() mutable -> typename Itree<F, R>::Go {
          return {ItreeF<F, R, Itree<F, R>>::tauf(rec(t0))};
        });
  } else {
    const auto &[e, k] =
        std::get<typename ItreeF<E, R, Itree<E, R>>::VisF>(t.v());
    return Itree<F, R>::lazy_([=, e = e, k = k,
                               rec =
                                   std::move(rec)]() mutable -> typename Itree<
        F, R>::Go {
      return {ItreeF<F, R, Itree<F, R>>::visf(
          h(std::type_identity<crane::obj>{}, e),
          crane::fn<Itree<F, R>(crane::obj)>(
              [=, rec = std::move(rec)](const crane::obj &x) -> Itree<F, R> {
                return rec(crane_call_erased(k, x));
              }))};
    });
  }
}

template <typename E, typename F, typename T, typename G>
Itree<F, T> Interp::translate(G &&h, const Itree<E, T> &t) {
  return Itree<F, T>::lazy_([=]() mutable -> Itree<F, T> {
    return translateF<E, F, T>(
        h,
        [=](Itree<E, T> _x0) -> Itree<F, T> {
          return translate<E, F, T>(h, _x0);
        },
        t.observe());
  });
}
