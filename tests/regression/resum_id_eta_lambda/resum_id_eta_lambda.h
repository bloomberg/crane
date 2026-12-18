#pragma once
/// @file
/// Crane bug: under `case_` of unapplied subevent-polymorphic handlers, the
/// `ReSum_id` dictionary argument (`Id_ IFun`) is emitted as a two-parameter
/// lambda where `Id_<obj, C>` is a one-argument function.
///
/// Observed (86aac86af): CategoryOps::template ReSum_id\<std::any,
/// std::function\<std::any(std::any)\>\>( [](std::any, const auto \&eta0_) {
/// return Function::Id_IFun(eta0_); }, std::any())
/// `Id_ obj C := forall a : obj, C a a`: the slot is
/// `std::function<std::function<std::any(std::any)>(std::any)>`, so the lambda
/// must take the (erased) object only and return the IFun, as it does when
/// `fused_trigger` is applied directly: [](std::any) { return
/// crane_erase_fn\<std::any\>(Function::Id_IFun); } Here the handler is passed
/// unapplied to `case_`, and the eta-expanded IFun argument is folded into the
/// dictionary lambda's parameters. Diagnostic: error: no matching function for
/// call to 'ReSum_id'.
///
/// Reduced from Vellvm, `Semantics/InterpretationStack.v`
/// `interp_vellvm_h := case_ (fused_trigger (F := ExternalCallE)) (case_ ...)`
/// with ``fused_trigger {F}
/// `{F -< MCFGEbot} := fun _ e s => r <- trigger e;; ret (s, r)``: found behind Vellvm's interp_mcfg error on 86aac86af.

#include "crane_fn.h"
#include "lazy.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// `nat` is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in `nat` can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`.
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

/// The identity morphism for the object `a : obj` is written `id_ a`.
template <typename Obj, typename C> using Id_ = crane::fn<C(Obj)>;
/// Given two morphisms `f` and `g` with a common endpoint, their composition
/// (or con(cat)enation) is written `cat f g` or `f >>> g`.
template <typename Obj, typename C>
using Cat = crane::fn<C(Obj, Obj, Obj, C, C)>;
/// Case analysis on a sum.
template <typename Obj, typename C>
using Case = crane::fn<C(Obj, Obj, Obj, C, C)>;
/// Injection into the left component.
template <typename Obj, typename C> using Inl = crane::fn<C(Obj, Obj)>;
/// Injection into the right component.
template <typename Obj, typename C> using Inr = crane::fn<C(Obj, Obj)>;
template <typename Obj, typename C> using ReSum = C;

struct CategoryOps {
  template <typename Obj, typename C>
  static C id_(const std::type_identity_t<Id_<Obj, C>> &id_0, const Obj &x);
  template <typename Obj, typename C>
  static C cat(const std::type_identity_t<Cat<Obj, C>> &cat0, const Obj &x,
               const Obj &x0, const Obj &x1, const C &x2, const C &x3);
  template <typename Obj, typename C, typename F>
  static C case_(F &&_x, const std::type_identity_t<Case<Obj, C>> &case_0,
                 const Obj &x, const Obj &x0, const Obj &x1, const C &x2,
                 const C &x3);
  template <typename Obj, typename C, typename F>
  static C inl_(F &&_x, const std::type_identity_t<Inl<Obj, C>> &inl,
                const Obj &x, const Obj &x0);
  template <typename Obj, typename C, typename F>
  static C inr_(F &&_x, const std::type_identity_t<Inr<Obj, C>> &inr,
                const Obj &x, const Obj &x0);
  template <typename Obj, typename C>
  static C resum(const Obj &_x, const Obj &_x0, C reSum);
  /// The instance weights on `ReSum_inl` (8) and `ReSum_inr` (9) are so that,
  /// if you have a list `E +' E +' F` (associated to the right:
  /// `E +' (E +' F)`), then the first one will be picked for the inclusion
  /// `E -< E +' E +' F`.
  template <typename Obj, typename C>
  static ReSum<Obj, C> ReSum_id(const std::type_identity_t<Id_<Obj, C>> &id_0,
                                const Obj &a);
  template <typename Obj, typename C, typename F>
    requires std::is_invocable_r_v<Obj, F &, const Obj &, const Obj &>
  static ReSum<Obj, C>
  ReSum_inl(F &&bif, const std::type_identity_t<Cat<Obj, C>> &h0,
            const std::type_identity_t<Inl<Obj, C>> &h2, const Obj &a,
            const Obj &b, const Obj &c, C h4);
  template <typename Obj, typename C, typename F>
    requires std::is_invocable_r_v<Obj, F &, const Obj &, const Obj &>
  static ReSum<Obj, C>
  ReSum_inr(F &&bif, const std::type_identity_t<Cat<Obj, C>> &h0,
            const std::type_identity_t<Inr<Obj, C>> &h3, const Obj &a,
            const Obj &b, const Obj &c, C h4);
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
      const auto &[e, h0] =
          std::get<typename ItreeF<E, T, Itree<E, T>>::VisF>(_sv.v());
      return Itree<E, U>::go(ItreeF<E, U, Itree<E, U>>::visf(
          e, crane::fn<Itree<E, U>(crane::obj)>([=, h0 = h0, k = std::move(k)](
                 const crane::obj &x) -> Itree<E, U> {
               return subst<E, T, U>(k, crane_call_erased(h0, x));
             })));
    }
  }

  template <typename E, typename T, typename U>
  static Itree<E, U> bind(const Itree<E, T> &u,
                          std::type_identity_t<crane::fn<Itree<E, U>(T)>> k) {
    return subst<E, T, U>(std::move(k), u);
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

struct Function {
  /// The identity function.
  static crane::obj Id_IFun(crane::obj e);
  /// Function composition.
  static crane::obj Cat_IFun(const IFun<crane::obj, crane::obj> &f1,
                             const IFun<crane::obj, crane::obj> &f2,
                             crane::obj e);
  /// The coproduct is case analysis on sums.
  template <typename A, typename B, typename T, typename F, typename G>
  static std::invoke_result_t<F &, std::type_identity<T>,
                              crane::rebind_t<A, T> &>
  case_sum1(F &&f, G &&g, const Sum1<A, B, T> &ab);
  static crane::obj Case_sum1(const IFun<crane::obj, crane::obj> &x,
                              const IFun<crane::obj, crane::obj> &x0,
                              crane::obj x1);
  static crane::obj Inl_sum1(crane::obj x);
  static crane::obj Inr_sum1(crane::obj x);
};

struct Subevent {
  template <typename E, typename F, typename T>
  static crane::rebind_t<F, T>
  subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h0,
           crane::rebind_t<E, T> x);
};

template <typename I>
concept Params = requires {
  typename I::ptr;
} && (requires {
  {
    I::zero()
  }
  -> std::convertible_to<typename I::ptr>;
} || requires {
  {
    I::zero
  }
  -> std::convertible_to<typename I::ptr>;
});

struct ResumIdEtaLambda {
  template <typename S, template <typename> class M, typename A>
  using stateT = crane::fn<M<std::pair<S, A>>(S)>;
  using ptr = crane::obj;

  template <typename ptr> struct aE {
    // DATA
    ptr a0;

    // ACCESSORS
    aE<ptr> clone() const { return {a0}; }

    template <typename U> operator aE<U>() const { return {a0}; }

    // CREATORS
    static aE<ptr> a(ptr a0) { return {std::move(a0)}; }
  };

  enum class BE { B };
  enum class CE { C };
  template <typename ptr, typename X>
  using BotE = Sum1<aE<ptr>, Sum1<BE, CE, crane::obj>, X>;

  template <typename CraneP0> struct crane_carrier_tch_6c159993d2c4c06f {
    template <typename CraneTcArg>
    using c = Itree<BotE<typename CraneP0::ptr, crane::obj>, CraneTcArg>;
  };

  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0, typename T1 = void, typename T2, typename CraneP0>
  static stateT<Nat, crane_carrier_tch_6c159993d2c4c06f<_tcI0>::template c, T2>
  fused_trigger(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h0, CraneP0 e) {
    return [=, e = std::move(e), h0 = std::move(h0)](const Nat &s) {
      return ITree::bind<BotE<typename _tcI0::ptr, crane::obj>, T2,
                         std::pair<Nat, T2>>(
          ITree::trigger<BotE<typename _tcI0::ptr, crane::obj>, T2>(
              Subevent::subevent<crane::obj,
                                 Sum1<aE<typename _tcI0::ptr>,
                                      Sum1<BE, CE, crane::obj>, crane::obj>,
                                 T2>(h0, e)),
          [=, s = s](const T2 &r) {
            return Itree<BotE<typename _tcI0::ptr, crane::obj>,
                         std::pair<Nat, T2>>::go(ItreeF<
                BotE<typename _tcI0::ptr, crane::obj>, std::pair<Nat, T2>,
                Itree<BotE<typename _tcI0::ptr, crane::obj>,
                      std::pair<Nat, T2>>>::retf(std::make_pair(s, r)));
          });
    };
  }

  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0, typename T1>
  static stateT<Nat, crane_carrier_tch_6c159993d2c4c06f<_tcI0>::template c, T1>
  h(Sum1<aE<typename _tcI0::ptr>, Sum1<BE, CE, crane::obj>, T1> x) {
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
        []() {
          return [](const auto &_x0)
              -> stateT<Nat, crane_carrier_tch_6c159993d2c4c06f<_tcI0>::template c, crane::obj> {
            return fused_trigger<_tcI0, void, crane::obj>(
                CategoryOps::ReSum_inl<crane::obj,
                                       crane::fn<crane::obj(crane::obj)>>(
                    [](const auto &, const auto &) { return crane::obj(); },
                    [](crane::obj, crane::obj, crane::obj, const auto &x1,
                       crane::fn<crane::obj(crane::obj)> x2) {
                      return [=, x2 = std::move(x2)](crane::obj _x0)
                          -> crane::obj {
                        return Function::Cat_IFun(
                            x1, crane::any_cast<IFun<crane::obj, crane::obj>>(
                                    std::move(x2)),
                            _x0);
                      };
                    },
                    [](crane::obj, crane::obj) {
                      return crane_erase_global<Function::Inl_sum1,
                                                crane::obj>();
                    },
                    crane::obj(),
                    crane::obj(),
                    crane::obj(),
                    CategoryOps::ReSum_id<crane::obj,
                                          crane::fn<crane::obj(crane::obj)>>(
                        [](crane::obj) {
                          return crane_erase_global<Function::Id_IFun,
                                                    crane::obj>();
                        },
                        crane::obj())),
                crane_convert<T1>(_x0));
          };
        }(),
        CategoryOps::case_<crane::obj, crane::fn<crane::obj(crane::obj)>>(
            [](const auto &, const auto &) { return crane::obj(); },
            [](crane::obj, crane::obj, crane::obj, const auto &x1,
               crane::fn<crane::obj(crane::obj)> x2) {
              return [=, x2 = std::move(x2)](crane::obj _x0) -> crane::obj {
                return Function::Case_sum1(
                    x1, crane::any_cast<IFun<crane::obj, crane::obj>>(
                            std::move(x2)),
                    _x0);
              };
            },
            crane::obj(),
            crane::obj(),
            crane::obj(),
            crane_erase_fn<crane::obj>([]() {
              return [](BE _x0)
                  -> stateT<Nat, crane_carrier_tch_6c159993d2c4c06f<_tcI0>::template c, crane::obj> {
                return fused_trigger<_tcI0, void, crane::obj>(
                    CategoryOps::ReSum_inr<crane::obj,
                                           crane::fn<crane::obj(crane::obj)>>(
                        [](const auto &, const auto &) { return crane::obj(); },
                        [](crane::obj, crane::obj, crane::obj, const auto &x1,
                           crane::fn<crane::obj(crane::obj)> x2) {
                          return [=, x2 = std::move(x2)](crane::obj _x0)
                              -> crane::obj {
                            return Function::Cat_IFun(
                                x1,
                                crane::any_cast<IFun<crane::obj, crane::obj>>(
                                    std::move(x2)),
                                _x0);
                          };
                        },
                        [](crane::obj, crane::obj) {
                          return crane_erase_global<Function::Inr_sum1,
                                                    crane::obj>();
                        },
                        crane::obj(),
                        crane::obj(),
                        crane::obj(),
                        CategoryOps::ReSum_inl<
                            crane::obj, crane::fn<crane::obj(crane::obj)>>(
                            [](const auto &, const auto &) {
                              return crane::obj();
                            },
                            [](crane::obj, crane::obj, crane::obj,
                               const auto &x1,
                               crane::fn<crane::obj(crane::obj)> x2) {
                              return [=, x2 = std::move(x2)](crane::obj _x0)
                                  -> crane::obj {
                                return Function::Cat_IFun(
                                    x1, crane::any_cast<
                                            IFun<crane::obj, crane::obj>>(
                                            std::move(x2)),
                                    _x0);
                              };
                            },
                            [](crane::obj, crane::obj) {
                              return crane_erase_global<Function::Inl_sum1,
                                                        crane::obj>();
                            },
                            crane::obj(),
                            crane::obj(),
                            crane::obj(),
                            CategoryOps::ReSum_id<
                                crane::obj, crane::fn<crane::obj(crane::obj)>>(
                                [](crane::obj) {
                                  return crane_erase_global<Function::Id_IFun,
                                                            crane::obj>();
                                },
                                crane::obj()))),
                    _x0);
              };
            }()),
            crane_erase_fn<crane::obj>([]() {
              return [](CE _x0)
                  -> stateT<Nat, crane_carrier_tch_6c159993d2c4c06f<_tcI0>::template c, crane::obj> {
                return fused_trigger<_tcI0, void, crane::obj>(
                    CategoryOps::ReSum_inr<crane::obj,
                                           crane::fn<crane::obj(crane::obj)>>(
                        [](const auto &, const auto &) { return crane::obj(); },
                        [](crane::obj, crane::obj, crane::obj, const auto &x1,
                           crane::fn<crane::obj(crane::obj)> x2) {
                          return [=, x2 = std::move(x2)](crane::obj _x0)
                              -> crane::obj {
                            return Function::Cat_IFun(
                                x1,
                                crane::any_cast<IFun<crane::obj, crane::obj>>(
                                    std::move(x2)),
                                _x0);
                          };
                        },
                        [](crane::obj, crane::obj) {
                          return crane_erase_global<Function::Inr_sum1,
                                                    crane::obj>();
                        },
                        crane::obj(),
                        crane::obj(),
                        crane::obj(),
                        CategoryOps::ReSum_inr<
                            crane::obj, crane::fn<crane::obj(crane::obj)>>(
                            [](const auto &, const auto &) {
                              return crane::obj();
                            },
                            [](crane::obj, crane::obj, crane::obj,
                               const auto &x1,
                               crane::fn<crane::obj(crane::obj)> x2) {
                              return [=, x2 = std::move(x2)](crane::obj _x0)
                                  -> crane::obj {
                                return Function::Cat_IFun(
                                    x1, crane::any_cast<
                                            IFun<crane::obj, crane::obj>>(
                                            std::move(x2)),
                                    _x0);
                              };
                            },
                            [](crane::obj, crane::obj) {
                              return crane_erase_global<Function::Inr_sum1,
                                                        crane::obj>();
                            },
                            crane::obj(),
                            crane::obj(),
                            crane::obj(),
                            CategoryOps::ReSum_id<
                                crane::obj, crane::fn<crane::obj(crane::obj)>>(
                                [](crane::obj) {
                                  return crane_erase_global<Function::Id_IFun,
                                                            crane::obj>();
                                },
                                crane::obj()))),
                    _x0);
              };
            }()))));
    return [=, x = std::move(x)](Nat x0) {
      return crane_convert<
          Itree<BotE<typename _tcI0::ptr, crane::obj>, std::pair<Nat, T1>>>(
          crane_any_cast<crane::fn<Itree<BotE<typename _tcI0::ptr, crane::obj>,
                                         std::pair<Nat, crane::obj>>(Nat)>>(
              case_1(Sum1<crane::obj, crane::obj, crane::obj>(x)))(
              std::move(x0)));
    };
  }

  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0>
  static Itree<BotE<typename _tcI0::ptr, crane::obj>, std::pair<Nat, Nat>>
  use_c(const Nat &s) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto h_1 =
        crane::immortal(h<_tcI0, Nat>(
            Sum1<aE<typename _tcI0::ptr>, Sum1<BE, CE, crane::obj>, Nat>::inr1(
                Sum1<BE, CE, Nat>::inr1(CE::C))));
    return h_1(s);
  }

  struct natParams {
    using ptr = Nat;

    static Nat zero() { return Nat::o(); }
  };

  static_assert(Params<natParams>);
  static inline const bool is_cc = []() {
    auto &&_sv = use_c<natParams>(Nat::s(Nat::o())).observe();
    if (std::holds_alternative<ItreeF<
            Sum1<aE<natParams::ptr>, Sum1<BE, CE, crane::obj>, crane::obj>,
            std::pair<Nat, Nat>,
            Itree<
                Sum1<aE<natParams::ptr>, Sum1<BE, CE, crane::obj>, crane::obj>,
                std::pair<Nat, Nat>>>::VisF>(_sv.v())) {
      const auto &[e, _] = std::get<ItreeF<
          Sum1<aE<natParams::ptr>, Sum1<BE, CE, crane::obj>, crane::obj>,
          std::pair<Nat, Nat>,
          Itree<Sum1<aE<natParams::ptr>, Sum1<BE, CE, crane::obj>, crane::obj>,
                std::pair<Nat, Nat>>>::VisF>(_sv.v());
      if (std::holds_alternative<
              Sum1<aE<natParams::ptr>, Sum1<BE, CE, crane::obj>,
                   crane::obj>::Inl1>(e.v())) {
        return false;
      } else {
        const auto &[s] =
            std::get<Sum1<aE<natParams::ptr>, Sum1<BE, CE, crane::obj>,
                          crane::obj>::Inr1>(e.v());
        if (std::holds_alternative<Sum1<BE, CE, crane::obj>::Inl1>(s.v())) {
          return false;
        } else {
          return true;
        }
      }
    } else {
      return false;
    }
  }();
};

template <typename Obj, typename C>
C CategoryOps::id_(const std::type_identity_t<Id_<Obj, C>> &id_0,
                   const Obj &x) {
  return id_0(x);
}

template <typename Obj, typename C>
C CategoryOps::cat(const std::type_identity_t<Cat<Obj, C>> &cat0, const Obj &x,
                   const Obj &x0, const Obj &x1, const C &x2, const C &x3) {
  return cat0(x, x0, x1, x2, x3);
}

template <typename Obj, typename C, typename F>
C CategoryOps::case_(F &&, const std::type_identity_t<Case<Obj, C>> &case_0,
                     const Obj &x, const Obj &x0, const Obj &x1, const C &x2,
                     const C &x3) {
  return case_0(x, x0, x1, x2, x3);
}

template <typename Obj, typename C, typename F>
C CategoryOps::inl_(F &&, const std::type_identity_t<Inl<Obj, C>> &inl,
                    const Obj &x, const Obj &x0) {
  return inl(x, x0);
}

template <typename Obj, typename C, typename F>
C CategoryOps::inr_(F &&, const std::type_identity_t<Inr<Obj, C>> &inr,
                    const Obj &x, const Obj &x0) {
  return inr(x, x0);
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

template <typename Obj, typename C, typename F>
  requires std::is_invocable_r_v<Obj, F &, const Obj &, const Obj &>
ReSum<Obj, C>
CategoryOps::ReSum_inl(F &&bif, const std::type_identity_t<Cat<Obj, C>> &h0,
                       const std::type_identity_t<Inl<Obj, C>> &h2,
                       const Obj &a, const Obj &b, const Obj &c, C h4) {
  return cat<Obj, C>(h0, a, b, bif(b, c), resum<Obj, C>(a, b, std::move(h4)),
                     inl_<Obj, C>(bif, h2, b, c));
}

template <typename Obj, typename C, typename F>
  requires std::is_invocable_r_v<Obj, F &, const Obj &, const Obj &>
ReSum<Obj, C>
CategoryOps::ReSum_inr(F &&bif, const std::type_identity_t<Cat<Obj, C>> &h0,
                       const std::type_identity_t<Inr<Obj, C>> &h3,
                       const Obj &a, const Obj &b, const Obj &c, C h4) {
  return cat<Obj, C>(h0, a, b, bif(c, b), resum<Obj, C>(a, b, std::move(h4)),
                     inr_<Obj, C>(bif, h3, c, b));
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

template <typename E, typename F, typename T>
crane::rebind_t<F, T>
Subevent::subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h0,
                   crane::rebind_t<E, T> x) {
  return crane_any_cast<crane::rebind_t<F, T>>(CategoryOps::resum(
      crane::obj(), crane::obj(), std::move(h0))(std::move(x)));
}
