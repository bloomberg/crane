#pragma once
/// @file
/// Crane bug: a handler combinator polymorphic in the target family
/// (`handle_intrinsic {E} (h : memE ~> stateT nat (itree E)) : intrE ~> stateT
/// nat (itree E)`), applied to an unapplied subevent-polymorphic
/// handler under a context that fixes the family (<tt>on_mem : stateT nat
/// (itree BotE) T -\> \.\.\.</tt>), is instantiated with the family `void`.
///
/// Observed (post-unapplied_subevent_handler install):
/// return on_mem\<T1\>(handle_intrinsic\<void, T1\>(
/// ... memM_interp\<void, std::any\>(...) ...
/// unapplied_subevent_handler (the handler passed straight to `on_mem`) is
/// fixed; one combinator in between still loses the family, which must
/// come from `on_mem`'s parameter type through `handle_intrinsic`'s result.
/// Diagnostics: `field has incomplete type 'void'`, `argument may not have
/// 'void' type`, `cannot form a reference to 'void'`, `no matching function for
/// call to 'trigger'`.
///
/// Reduced from Vellvm: <tt>Handlers/Memory\.v:94</tt> `handle_intrinsic` and
/// <tt>Semantics/InterpretationStack\.v:61</tt> `on_mem`, `fused_intrinsic :=
/// fun T e => on_mem (handle_intrinsic memM_interp e)`. The same shape recurs
/// for every fused handler: `handle_global_debug`, `handle_local_stack`,
/// `handle_local_debug`, `handle_stack`, `handle_memory`, `fused_trigger`
/// all come out <tt>\<_tcI0, void, \.\.\.\></tt> -- the bulk of Vellvm's 60
/// errors.

#include "crane_fn.h"
#include "fn.h"
#include "lazy.h"
#include "obj.h"
#include "shared_block.h"
#include <atomic>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct Empty_set;
struct Nat;
template <typename E, typename R, typename itree> struct ItreeF;
template <typename E, typename R> struct Itree;
template <typename E1, typename E2, typename X> struct Sum1;

/// Empty_set is a datatype with no inhabitant
struct Empty_set {
  Empty_set() = delete;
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

  bool eqb(const Nat &m) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const Nat *_loop_self = this;
    const Nat *_loop_m = &m;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return false;
        } else {
          const auto &[a00] = std::get<typename Nat::S>(_loop_m->v());
          _loop_self = crane_raw(a0);
          _loop_m = crane_raw(a00);
        }
      }
    }
  }
};

/// The identity morphism for the object `a : obj` is written `id_ a`.
template <typename obj, typename c> using Id_ = crane::fn<c(obj)>;
/// Given two morphisms `f` and `g` with a common endpoint, their
/// composition (or con(cat)enation) is written `cat f g` or `f >>> g`.
template <typename obj, typename c>
using Cat = crane::fn<c(obj, obj, obj, c, c)>;
/// Injection into the left component.
template <typename obj, typename c> using Inl = crane::fn<c(obj, obj)>;
template <typename obj, typename c> using ReSum = c;

struct CategoryOps {
  template <typename T1, typename T2>
  static T2 id_(const std::type_identity_t<Id_<T1, T2>> &id_0, const T1 &x0_);
  template <typename T1, typename T2>
  static T2 cat(const std::type_identity_t<Cat<T1, T2>> &cat0, const T1 &x0_,
                const T1 &x1_, const T1 &x2_, const T2 &x3_, const T2 &x4_);
  template <typename T1, typename T2, typename F0>
  static T2 inl_(F0 &&_x, const std::type_identity_t<Inl<T1, T2>> &inl,
                 const T1 &x0_, const T1 &x1_);
  template <typename T1, typename T2>
  static T2 resum(const T1 &_x, const T1 &_x0, T2 reSum);
  /// The instance weights on ReSum_inl (8) and ReSum_inr (9) are so that,
  /// if you have a list `E +' E +' F` (associated to the right:
  /// `E +' (E +' F)`), then the first one will be picked for the inclusion
  /// `E -< E +' E +' F`.
  template <typename T1, typename T2>
  static ReSum<T1, T2> ReSum_id(const std::type_identity_t<Id_<T1, T2>> &x0_,
                                const T1 &x1_);
  template <typename T1, typename T2, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const T1 &, const T1 &>
  static ReSum<T1, T2> ReSum_inl(F0 &&bif,
                                 const std::type_identity_t<Cat<T1, T2>> &h0,
                                 const std::type_identity_t<Inl<T1, T2>> &h2,
                                 const T1 &a, const T1 &b, const T1 &c, T2 h4);
};

/// The type itree is defined as the final coalgebra ("greatest
/// fixed point") of the functor itreeF.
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

  template <typename CraneU0, typename CraneU1, typename CraneU2>
  ItreeF(const ItreeF<CraneU0, CraneU1, CraneU2> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<
                  typename ItreeF<CraneU0, CraneU1, CraneU2>::RetF>(_other.v())) {
            const auto &[r] =
                std::get<typename ItreeF<CraneU0, CraneU1, CraneU2>::RetF>(
                    _other.v());
            return RetF{[&]() -> R {
              if constexpr (crane_convertible<R, const CraneU1 &>) {
                return crane_convert<R>(r);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else if (
              std::holds_alternative<
                  typename ItreeF<CraneU0, CraneU1, CraneU2>::TauF>(_other.v())) {
            const auto &[t] =
                std::get<typename ItreeF<CraneU0, CraneU1, CraneU2>::TauF>(
                    _other.v());
            return TauF{[&]() -> itree {
              if constexpr (crane_convertible<itree, const CraneU2 &>) {
                return crane_convert<itree>(t);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[x, e] =
                std::get<typename ItreeF<CraneU0, CraneU1, CraneU2>::VisF>(
                    _other.v());
            return VisF{
                [&]() -> E {
                  if constexpr (crane_convertible<E, const CraneU0 &>) {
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

/// We define non-recursive types such as itreeF using the `Variant`
/// command. The main practical difference from `Inductive` is that
/// `Variant` does not generate any induction schemes (which are
/// unnecessary).
template <typename E, typename R> struct Itree {
  // TYPES
  template <typename CraneS0 = Itree<E, R>> struct Go_ {
    ItreeF<E, R, CraneS0> _observe;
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

  template <typename CraneU0, typename CraneU1>
  Itree(const Itree<CraneU0, CraneU1> &_other)
      : lazy_v_(crane::lazy<variant_t>::converted_from(
      _other.lazy_cell(), [=]() -> variant_t {
        const auto &[_observe] =
            std::get<typename Itree<CraneU0, CraneU1>::Go>(_other.v());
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

  /// We wrap the primitive projection observe_ in a function
  /// observe.
  const ItreeF<E, R, Itree<E, R>> &observe() const & {
    const auto &[_observe] = std::get<typename Itree<E, R>::Go>(this->v());
    return _observe;
  }

  /// We wrap the primitive projection observe_ in a function
  /// observe.
  ItreeF<E, R, Itree<E, R>> observe() const && {
    const auto &[_observe] = std::get<typename Itree<E, R>::Go>(this->v());
    return _observe;
  }
};

/// These are meant to be imported qualified, e.g., ITree::bind,
/// ITree::trigger, to avoid ambiguity with identifiers of the same
/// name (some of which are overloaded generalizations of these).
struct ITree {
  /// ITree::bind: monadic composition, tree substitution, sequencing of
  /// computations. `bind t k` is also denoted by `t >>= k` and using
  /// "do-notation" `x <- t ;; k x`.
  template <typename T1, typename T2, typename T3>
  static Itree<T1, T3>
  subst(std::type_identity_t<crane::fn<Itree<T1, T3>(T2)>> k,
        const Itree<T1, T2> &u) {
    auto &&_sv = u.observe();
    if (std::holds_alternative<typename ItreeF<T1, T2, Itree<T1, T2>>::RetF>(
            _sv.v())) {
      const auto &[r0] =
          std::get<typename ItreeF<T1, T2, Itree<T1, T2>>::RetF>(_sv.v());
      return k(r0);
    } else if (
        std::holds_alternative<typename ItreeF<T1, T2, Itree<T1, T2>>::TauF>(
            _sv.v())) {
      const auto &[t0] =
          std::get<typename ItreeF<T1, T2, Itree<T1, T2>>::TauF>(_sv.v());
      return Itree<T1, T3>::lazy_(
          [=, k = std::move(k)]() mutable -> typename Itree<T1,
                                                            T3>::Go {
            return {ItreeF<T1, T3, Itree<T1, T3>>::tauf(
                subst<T1, T2, T3>(std::move(k), t0))};
          });
    } else {
      const auto &[x, e0] =
          std::get<typename ItreeF<T1, T2, Itree<T1, T2>>::VisF>(_sv.v());
      return Itree<T1, T3>::go(ItreeF<T1, T3, Itree<T1, T3>>::visf(
          x,
          crane::fn<Itree<T1, T3>(crane::obj)>([=, e0 = e0, k = std::move(k)](
              const crane::obj &x0) -> Itree<T1, T3> {
            return subst<T1, T2, T3>(k, crane_call_erased(e0, x0));
          })));
    }
  }

  template <typename T1, typename T2, typename T3>
  static Itree<T1, T3>
  bind(const Itree<T1, T2> &u,
       std::type_identity_t<crane::fn<Itree<T1, T3>(T2)>> k) {
    return subst<T1, T2, T3>(std::move(k), u);
  }

  /// Atomic itrees triggering a single event.
  template <typename T1, typename T2>
  static Itree<T1, T2> trigger(crane::rebind_t<T1, T2> e) {
    return Itree<T1, T2>::go(ItreeF<T1, T2, Itree<T1, T2>>::visf(
        std::move(e),
        crane::fn<Itree<T1, T2>(crane::obj)>([](const crane::obj &x)
                                                 -> Itree<T1, T2> {
          return Itree<T1, T2>::go(
              ItreeF<T1, T2, Itree<T1, T2>>::retf(crane_any_cast<T2>(x)));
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

  template <typename CraneU0, typename CraneU1, typename CraneU2>
  Sum1(const Sum1<CraneU0, CraneU1, CraneU2> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<
                  typename Sum1<CraneU0, CraneU1, CraneU2>::Inl1>(_other.v())) {
            const auto &[a0] =
                std::get<typename Sum1<CraneU0, CraneU1, CraneU2>::Inl1>(
                    _other.v());
            return Inl1{[&]() -> E1 {
              if constexpr (crane_convertible<E1, const CraneU0 &>) {
                return crane_convert<E1>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] =
                std::get<typename Sum1<CraneU0, CraneU1, CraneU2>::Inr1>(
                    _other.v());
            return Inr1{[&]() -> E2 {
              if constexpr (crane_convertible<E2, const CraneU1 &>) {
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
  template <typename s, template <typename> class m, typename a>
  using stateT = crane::fn<m<std::pair<s, a>>(s)>;
};

/// The name of the category.
template <typename e, typename f> using IFun = crane::fn<f(e)>;

struct Function {
  /// The identity function.
  static crane::obj Id_IFun(crane::obj e);
  /// Function composition.
  static crane::obj Cat_IFun(const IFun<crane::obj, crane::obj> &f1,
                             const IFun<crane::obj, crane::obj> &f2,
                             crane::obj e);
  static crane::obj Inl_sum1(crane::obj x);
};

struct Subevent {
  template <typename T1, typename T2, typename T3>
  static crane::rebind_t<T2, T3>
  subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h,
           crane::rebind_t<T1, T3> x);
};

template <typename CraneP0> struct crane_carrier_tch_f0580980f5c54262 {
  template <typename CraneTcArg> using c = Itree<CraneP0, CraneTcArg>;
};

struct HandlerCombinatorFamily {
  enum class MemE { LOAD };
  enum class IntrE { INTR };
  enum class FailE { FAIL };

  struct noE {
    noE() = delete;
  };

  template <typename x> using BotE = Sum1<FailE, noE, x>;

  template <typename T1, typename T2>
  static Monads::template stateT<
      Nat, crane_carrier_tch_f0580980f5c54262<T1>::template c, T2>
  memM_interp(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h, MemE) {
    return [=, h = std::move(h)](const Nat &s)
        -> Itree<T1, std::pair<Nat, T2>> {
      if (s.eqb(Nat::o())) {
        return ITree::template bind<T1, Empty_set, std::pair<Nat, Nat>>(
            ITree::template trigger<T1, Empty_set>(
                Subevent::template subevent<FailE, T1, Empty_set>(h,
                                                                  FailE::FAIL)),
            [](Empty_set) -> Itree<T1, std::pair<Nat, Nat>> {
              throw std::logic_error("absurd case");
            });
      }
      return Itree<T1, std::pair<Nat, T2>>::go(
          ItreeF<T1, std::pair<Nat, T2>, Itree<T1, std::pair<Nat, T2>>>::retf(
              std::make_pair(s, s)));
    };
  }

  template <typename T1, typename T2, typename F0>
  static Monads::template stateT<
      Nat, crane_carrier_tch_f0580980f5c54262<T1>::template c, T2>
  handle_intrinsic(F0 &&h, IntrE) {
    return h(std::type_identity<Nat>{}, MemE::LOAD);
  }

  template <typename CraneTcArg>
  using crane_carrier_tc_e4b67e60f94a9e42 = Itree<BotE<crane::obj>, CraneTcArg>;

  template <typename T1>
  static Monads::template stateT<Nat, crane_carrier_tc_e4b67e60f94a9e42, T1>
  on_mem(std::type_identity_t<
      Monads::template stateT<Nat, crane_carrier_tc_e4b67e60f94a9e42, T1>> f) {
    return f;
  }

  template <typename T1>
  static Monads::template stateT<Nat, crane_carrier_tc_e4b67e60f94a9e42, T1>
  fused_intrinsic(IntrE e) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto resum_inl =
        crane::immortal(CategoryOps::template ReSum_inl<
            crane::obj, crane::fn<crane::obj(crane::obj)>>(
            [](const auto &, const auto &) { return crane::obj(); },
            [](crane::obj, crane::obj, crane::obj, const auto &x,
               crane::fn<crane::obj(crane::obj)> x0) {
              return [=, x0 = std::move(x0)](crane::obj _x0) -> crane::obj {
                return Function::Cat_IFun(
                    x, crane::any_cast<IFun<crane::obj, crane::obj>>(
                           std::move(x0)),
                    _x0);
              };
            },
            [](crane::obj,
               crane::obj) {
              return crane_erase_global<Function::Inl_sum1, crane::obj>();
            },
            crane::obj(),
            crane::obj(),
            crane::obj(),
            CategoryOps::template ReSum_id<crane::obj,
                                           crane::fn<crane::obj(crane::obj)>>(
                [](crane::obj) {
                  return crane_erase_global<Function::Id_IFun, crane::obj>();
                },
                crane::obj())));
    return on_mem<T1>(handle_intrinsic<BotE<crane::obj>, T1>(
        [=]<typename T>(std::type_identity<T>,
                        MemE x0_) {
          return memM_interp<BotE<crane::obj>, T>(resum_inl, x0_);
        },
        e));
  }

  static inline const Itree<BotE<crane::obj>, std::pair<Nat, Nat>> out =
      crane::any_cast<Itree<BotE<crane::obj>, std::pair<Nat, Nat>>>(
          fused_intrinsic<Nat>(IntrE::INTR)(
              Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))));
  static inline const bool is_five = []() {
    auto &&_sv = out.observe();
    if (std::holds_alternative<typename ItreeF<
            Sum1<FailE, noE, crane::obj>, std::pair<Nat, Nat>,
            Itree<Sum1<FailE, noE, crane::obj>, std::pair<Nat, Nat>>>::RetF>(
            _sv.v())) {
      const auto &[r0] = std::get<typename ItreeF<
          Sum1<FailE, noE, crane::obj>, std::pair<Nat, Nat>,
          Itree<Sum1<FailE, noE, crane::obj>, std::pair<Nat, Nat>>>::RetF>(
          _sv.v());
      const auto &[_, n] = r0;
      return n.eqb(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))));
    } else {
      return false;
    }
  }();
};

template <typename T1, typename T2>
T2 CategoryOps::id_(const std::type_identity_t<Id_<T1, T2>> &id_0,
                    const T1 &x0_) {
  return id_0(x0_);
}

template <typename T1, typename T2>
T2 CategoryOps::cat(const std::type_identity_t<Cat<T1, T2>> &cat0,
                    const T1 &x0_, const T1 &x1_, const T1 &x2_, const T2 &x3_,
                    const T2 &x4_) {
  return cat0(x0_, x1_, x2_, x3_, x4_);
}

template <typename T1, typename T2, typename F0>
T2 CategoryOps::inl_(F0 &&, const std::type_identity_t<Inl<T1, T2>> &inl,
                     const T1 &x0_, const T1 &x1_) {
  return inl(x0_, x1_);
}

template <typename T1, typename T2>
T2 CategoryOps::resum(const T1 &, const T1 &, T2 reSum) {
  return reSum;
}

template <typename T1, typename T2>
ReSum<T1, T2>
CategoryOps::ReSum_id(const std::type_identity_t<Id_<T1, T2>> &x0_,
                      const T1 &x1_) {
  return CategoryOps::template id_<T1, T2>(x0_, x1_);
}

template <typename T1, typename T2, typename F0>
  requires std::is_invocable_r_v<T1, F0 &, const T1 &, const T1 &>
ReSum<T1, T2>
CategoryOps::ReSum_inl(F0 &&bif, const std::type_identity_t<Cat<T1, T2>> &h0,
                       const std::type_identity_t<Inl<T1, T2>> &h2, const T1 &a,
                       const T1 &b, const T1 &c, T2 h4) {
  return CategoryOps::template cat<T1, T2>(
      h0, a, b, bif(b, c),
      CategoryOps::template resum<T1, T2>(a, b, std::move(h4)),
      CategoryOps::template inl_<T1, T2>(bif, h2, b, c));
}

template <typename T1, typename T2, typename T3>
crane::rebind_t<T2, T3>
Subevent::subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h,
                   crane::rebind_t<T1, T3> x) {
  return crane_any_cast<crane::rebind_t<T2, T3>>(CategoryOps::resum(
      crane::obj(), crane::obj(), std::move(h))(std::move(x)));
}
