#pragma once
/// @file
/// Two handlers answering `stateT nat (itree voidE)` joined by `case_`, with no
/// Crane monad module imported, so `itree` is extracted as any coinductive type
/// is, under `CRANE_CHECK_IR`. Each handler reaches `case_`'s erased morphism
/// slot as a forwarding lambda boxed by `crane_erase_fn`; the handler's bare
/// name, which the forwarding lambda replaces, is not lowered into that slot
/// first. `t = 96`, as Rocq computes it. Found by Ephyra (FZ_RANK2).

#include "crane_fn.h"
#include "lazy.h"
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// Case analysis on a sum.
template <typename Obj, typename C>
using Case = crane::fn<C(Obj, Obj, Obj, C, C)>;

struct CategoryOps {
  template <typename Obj, typename C, typename F>
  static C case_(F &&_x, const std::type_identity_t<Case<Obj, C>> &case_0,
                 const Obj &x, const Obj &x0, const Obj &x1, const C &x2,
                 const C &x3);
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
    E e;
    crane::fn<itree(crane::obj)> k;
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
            const auto &[e, k] =
                std::get<typename ItreeF<U0, U1, U2>::VisF>(_other.v());
            return VisF{
                [&]() -> E {
                  if constexpr (crane_convertible<E, const U0 &>) {
                    return crane_convert<E>(e);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                crane_convert<crane::fn<itree(crane::obj)>>(k)};
          }
        }()) {}

  static ItreeF<E, R, itree> retf(R r) {
    return ItreeF<E, R, itree>(RetF{std::move(r)});
  }

  static ItreeF<E, R, itree> tauf(itree t) {
    return ItreeF<E, R, itree>(TauF{std::move(t)});
  }

  static ItreeF<E, R, itree> visf(E e, crane::fn<itree(crane::obj)> k) {
    return ItreeF<E, R, itree>(VisF{std::move(e), std::move(k)});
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
  Itree(const Itree<U0, U1> &_other)
      : lazy_v_(crane::lazy<variant_t>::converted_from(
      _other.lazy_cell(), [=]() -> variant_t {
        const auto &[_observe] =
            std::get<typename Itree<U0, U1>::Go>(_other.v());
        return Go{crane_convert<ItreeF<E, R, Itree<E, R>>>(_observe)};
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

struct Monads {
  template <typename S, template <typename> class M, typename A>
  using stateT = crane::fn<M<std::pair<S, A>>(S)>;
};

/// The name of the category.
template <typename E, typename F> using IFun = crane::fn<F(E)>;

struct Function {
  /// The coproduct is case analysis on sums.
  template <typename A, typename B, typename T, typename F, typename G>
  static std::invoke_result_t<F &, std::type_identity<T>,
                              crane::rebind_t<A, T> &>
  case_sum1(F &&f, G &&g, const Sum1<A, B, T> &ab);
  static crane::obj Case_sum1(const IFun<crane::obj, crane::obj> &x,
                              const IFun<crane::obj, crane::obj> &x0,
                              crane::obj x1);
};

struct CaseStateHandlersUnmappedTypedFitIr {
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
  static std::optional<R> runv(uint64_t fuel, const Itree<voidE, R> &t0) {
    if (fuel == 0) {
      return std::optional<R>();
    }
    uint64_t f = fuel - 1;
    auto &&_sv = t0.observe();
    if (std::holds_alternative<typename ItreeF<voidE, R,
                                               Itree<voidE, R>>::RetF>(_sv.v())) {
      const auto &[r] =
          std::get<typename ItreeF<voidE, R, Itree<voidE, R>>::RetF>(_sv.v());
      return std::make_optional<R>(r);
    } else if (std::holds_alternative<
                   typename ItreeF<voidE, R, Itree<voidE, R>>::TauF>(_sv.v())) {
      const auto &[t_] =
          std::get<typename ItreeF<voidE, R, Itree<voidE, R>>::TauF>(_sv.v());
      return runv<R>(f, t_);
    } else {
      throw std::logic_error("absurd case");
    }
  }

  template <typename CraneTcArg>
  using crane_carrier_tc_17aff519990ae55b = Itree<voidE, CraneTcArg>;

  template <typename T1>
  static Monads::stateT<uint64_t, crane_carrier_tc_17aff519990ae55b, T1>
  hc(CntE e) {
    return [=](uint64_t s) -> Itree<voidE, std::pair<uint64_t, T1>> {
      switch (e) {
      case CntE::TICK: {
        return Itree<voidE, std::pair<uint64_t, T1>>::go(
            ItreeF<voidE, std::pair<uint64_t, T1>,
                   Itree<voidE, std::pair<uint64_t, T1>>>::retf(
                std::make_pair(s + 1, []() -> T1 {
                  if constexpr (crane_convertible<T1, const std::monostate &>) {
                    return crane_convert<T1>(std::monostate{});
                  } else {
                    throw std::logic_error("unreachable: impossible dependent "
                                           "match branch");
                  }
                }())));
      }
      case CntE::RD: {
        return Itree<voidE, std::pair<uint64_t, T1>>::go(
            ItreeF<voidE, std::pair<uint64_t, T1>,
                   Itree<voidE, std::pair<uint64_t, T1>>>::retf(
                std::make_pair(s, s)));
      }
      default:
        std::unreachable();
      }
    };
  }

  template <typename T1>
  static Monads::stateT<uint64_t, crane_carrier_tc_17aff519990ae55b, T1>
  hl(logE e) {
    return [=, e = std::move(e)](uint64_t s) {
      const auto &[n] = e;
      return Itree<voidE, std::pair<uint64_t, T1>>::go(
          ItreeF<voidE, std::pair<uint64_t, T1>,
                 Itree<voidE, std::pair<uint64_t, T1>>>::retf(
              std::make_pair(s * 3 + n, []() -> T1 {
                if constexpr (crane_convertible<T1, const std::monostate &>) {
                  return crane_convert<T1>(std::monostate{});
                } else {
                  throw std::logic_error("unreachable: impossible dependent "
                                         "match branch");
                }
              }())));
    };
  }

  template <typename T1>
  static Monads::stateT<uint64_t, crane_carrier_tc_17aff519990ae55b, T1>
  hs(Sum1<CntE, logE, T1> x) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto case_1 = crane::immortal(CategoryOps::case_<
        crane::obj, crane::fn<crane::obj(crane::obj)>>(
        [](const auto &, const auto &) { return crane::obj(); },
        [](crane::obj, crane::obj, crane::obj, const auto &x1,
           crane::fn<crane::obj(crane::obj)> x2) {
          return [=, x2 = std::move(x2)](crane::obj _x0) -> crane::obj {
            return Function::Case_sum1(
                x1,
                crane::any_cast<IFun<crane::obj, crane::obj>>(std::move(x2)),
                _x0);
          };
        },
        crane::obj(),
        crane::obj(),
        crane::obj(),
        crane_erase_fn<crane::obj>(
            [](const CntE &a0)
                -> Monads::stateT<uint64_t, crane_carrier_tc_17aff519990ae55b, crane::obj> {
              return hc<crane::obj>(crane_convert<CntE>(a0));
            }),
        crane_erase_fn<crane::obj>(
            [](const logE &a0)
                -> Monads::stateT<uint64_t, crane_carrier_tc_17aff519990ae55b, crane::obj> {
              return hl<crane::obj>(crane_convert<logE>(a0));
            })));
    return [=, x = std::move(x)](uint64_t x0) {
      return crane_convert<Itree<voidE, std::pair<uint64_t, T1>>>(
          crane_any_cast<crane::fn<
              Itree<voidE, std::pair<uint64_t, crane::obj>>(uint64_t)>>(
              case_1(Sum1<crane::obj, crane::obj, crane::obj>(x)))(x0));
    };
  }

  static uint64_t obv2(const Itree<voidE, std::pair<uint64_t, uint64_t>> &t0);
  static inline const uint64_t t = obv2(
      hs<uint64_t>(Sum1<CntE, logE, uint64_t>::inl1(CntE::RD))(UINT64_C(3)));
};

template <typename Obj, typename C, typename F>
C CategoryOps::case_(F &&, const std::type_identity_t<Case<Obj, C>> &case_0,
                     const Obj &x, const Obj &x0, const Obj &x1, const C &x2,
                     const C &x3) {
  return case_0(x, x0, x1, x2, x3);
}

template <typename A, typename B, typename T, typename F, typename G>
std::invoke_result_t<F &, std::type_identity<T>, crane::rebind_t<A, T> &>
Function::case_sum1(F &&f, G &&g, const Sum1<A, B, T> &ab) {
  if (std::holds_alternative<typename Sum1<A, B, T>::Inl1>(ab.v())) {
    const auto &[a] = std::get<typename Sum1<A, B, T>::Inl1>(ab.v());
    return f(std::type_identity<T>{}, a);
  } else {
    const auto &[b] = std::get<typename Sum1<A, B, T>::Inr1>(ab.v());
    return g(std::type_identity<T>{}, b);
  }
}
