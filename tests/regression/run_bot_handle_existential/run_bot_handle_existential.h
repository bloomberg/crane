#pragma once
/// @file
/// Crane bug (vanilla ITree): in a cofixpoint walking an itree, the call to an
/// event handler whose result index is the `VisF`'s existential answer type is
/// instantiated at the walker's *own* type variable.
///
/// Observed (86aac86af), inside a `Context {Pa : Params}` section: template
/// \<Params _tcI0, typename T1\> static Sum\<Run_error, T1\> handle_bot(const
/// Sum1\<outE\<typename _tcI0::ptr\>, FailE, T1\> \&e) { ... return
/// Sum\<Run_error, T1\>::inr(std::monostate{}); ... // `Out _ => inr tt`, T :=
/// unit ... // in run_bot\<_tcI0, T1\>, T1 = the tree's result type X: auto
/// \&\&_sv0 = handle_bot\<_tcI0, T1\>(x); `handle_bot`'s `T` is the `VisF`'s
/// existential (erased, `std::any`), not `run_bot`'s `X`. Instantiated at
/// `X := nat`: error: no viable conversion from 'std::monostate' to 'Nat' With
/// closed families (no Params section) the same file compiles and runs.
///
/// Reduced from Vellvm, `Semantics/Run.v` `handle_bot` / `run_bot`: the
/// remaining
/// `no viable conversion from 'std::monostate' to 'std::pair<std::pair<State<...>, ...>>'`
/// (Vellvm's `X` is `Res dvalue`). The vanilla counterpart of
/// handler_loop_call_drops_result_targ (which uses ITreeReified).

#include "crane_fn.h"
#include "lazy.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in nat can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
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
    // Tail recursion as a loop.
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[n_] = std::get<Nat::S>(_sv.v());
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return false;
        } else {
          const auto &[m_] = std::get<Nat::S>(cur_m->v());
          cur = n_.get();
          cur_m = m_.get();
        }
      }
    }
  }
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

/// The type itree is defined as the final coalgebra ("greatest fixed point") of
/// the functor itreeF.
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

/// We define non-recursive types such as itreeF using the `Variant` command.
/// The main practical difference from `Inductive` is that `Variant` does not
/// generate any induction schemes (which are unnecessary).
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

  /// We wrap the primitive projection observe_ in a function observe.
  const ItreeF<E, R, Itree<E, R>> &observe() const & {
    const auto &[observe_] = std::get<typename Itree<E, R>::Go>(this->v());
    return observe_;
  }

  /// We wrap the primitive projection observe_ in a function observe.
  ItreeF<E, R, Itree<E, R>> observe() const && {
    const auto &[observe_] = std::get<typename Itree<E, R>::Go>(this->v());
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

struct RunBotHandleExistential {
  using ptr = crane::obj;
  enum class Run_error { FAILED };

  template <typename ptr> struct outE {
    // DATA
    ptr a0;

    // ACCESSORS
    outE<ptr> clone() const { return {a0}; }

    template <typename CraneU> operator outE<CraneU>() const { return {a0}; }

    // CREATORS
    static outE<ptr> out(ptr a0) { return {std::move(a0)}; }
  };

  enum class FailE { FAIL };
  template <typename ptr, typename X> using BotE = Sum1<outE<ptr>, FailE, X>;

  template <Params ParamsI, typename T>
  static Sum<Run_error, T> handle_bot(const BotE<typename ParamsI::ptr, T> &e) {
    if (std::holds_alternative<
            typename Sum1<outE<typename ParamsI::ptr>, FailE, T>::Inl1>(e.v())) {
      return Sum<Run_error, T>::inr([]() -> T {
        if constexpr (crane_convertible<T, const std::monostate &>) {
          return crane_convert<T>(std::monostate{});
        } else {
          throw std::logic_error("unreachable: impossible dependent match "
                                 "branch");
        }
      }());
    } else {
      return Sum<Run_error, T>::inl(Run_error::FAILED);
    }
  }

  template <Params ParamsI, typename X>
  static Itree<crane::obj, Sum<Run_error, X>> run_bot(
      const Itree<Sum1<outE<typename ParamsI::ptr>, FailE, crane::obj>, X> &t) {
    auto &&_sv = t.observe();
    if (std::holds_alternative<typename ItreeF<
            Sum1<outE<typename ParamsI::ptr>, FailE, crane::obj>, X,
            Itree<Sum1<outE<typename ParamsI::ptr>, FailE, crane::obj>,
                  X>>::RetF>(_sv.v())) {
      const auto &[x] = std::get<typename ItreeF<
          Sum1<outE<typename ParamsI::ptr>, FailE, crane::obj>, X,
          Itree<Sum1<outE<typename ParamsI::ptr>, FailE, crane::obj>,
                X>>::RetF>(_sv.v());
      return Itree<crane::obj, Sum<Run_error, X>>::go(
          ItreeF<crane::obj, Sum<Run_error, X>,
                 Itree<crane::obj, Sum<Run_error, X>>>::retf(
              Sum<Run_error, X>::inr(x)));
    } else if (std::holds_alternative<typename ItreeF<
                   Sum1<outE<typename ParamsI::ptr>, FailE, crane::obj>, X,
                   Itree<Sum1<outE<typename ParamsI::ptr>, FailE, crane::obj>,
                         X>>::TauF>(_sv.v())) {
      const auto &[t_] = std::get<typename ItreeF<
          Sum1<outE<typename ParamsI::ptr>, FailE, crane::obj>, X,
          Itree<Sum1<outE<typename ParamsI::ptr>, FailE, crane::obj>,
                X>>::TauF>(_sv.v());
      return Itree<crane::obj, Sum<Run_error, X>>::lazy_(
          [=]() mutable -> typename Itree<crane::obj, Sum<Run_error, X>>::Go {
            return {ItreeF<crane::obj, Sum<Run_error, X>,
                           Itree<crane::obj, Sum<Run_error, X>>>::tauf(
                run_bot<ParamsI, X>(t_))};
          });
    } else {
      const auto &[e, k] = std::get<typename ItreeF<
          Sum1<outE<typename ParamsI::ptr>, FailE, crane::obj>, X,
          Itree<Sum1<outE<typename ParamsI::ptr>, FailE, crane::obj>,
                X>>::VisF>(_sv.v());
      auto &&_sv0 = handle_bot<ParamsI>(e);
      if (std::holds_alternative<Sum<Run_error, crane::obj>::Inl>(_sv0.v())) {
        return Itree<crane::obj, Sum<Run_error, X>>::go(
            ItreeF<crane::obj, Sum<Run_error, X>,
                   Itree<crane::obj, Sum<Run_error, X>>>::retf(
                Sum<Run_error, X>::inl(Run_error::FAILED)));
      } else {
        const auto &[a] = std::get<Sum<Run_error, crane::obj>::Inr>(_sv0.v());
        return Itree<crane::obj, Sum<Run_error, X>>::lazy_(
            [=, k = k]() mutable -> typename Itree<crane::obj,
                                                   Sum<Run_error, X>>::Go {
              return {ItreeF<crane::obj, Sum<Run_error, X>,
                             Itree<crane::obj, Sum<Run_error, X>>>::tauf(
                  run_bot<ParamsI, X>(crane_call_erased(k, a)))};
            });
      }
    }
  }

  template <Params ParamsI>
  static Itree<BotE<typename ParamsI::ptr, crane::obj>, Nat> prog() {
    return Itree<BotE<typename ParamsI::ptr, crane::obj>, Nat>::go(
        ItreeF<BotE<typename ParamsI::ptr, crane::obj>, Nat,
               Itree<BotE<typename ParamsI::ptr, crane::obj>, Nat>>::visf(
            Sum1<outE<typename ParamsI::ptr>, FailE,
                 outE<typename ParamsI::ptr>>::inl1(
                outE<typename ParamsI::ptr>::out(ParamsI::zero())),
            crane::fn<
                Itree<BotE<typename ParamsI::ptr, crane::obj>, Nat>(crane::obj)>(
                [](const crane::obj &)
                    -> Itree<BotE<typename ParamsI::ptr, crane::obj>, Nat> {
                  return Itree<BotE<typename ParamsI::ptr, crane::obj>,
                               Nat>::go(ItreeF<
                      BotE<typename ParamsI::ptr, crane::obj>, Nat,
                      Itree<BotE<typename ParamsI::ptr, crane::obj>,
                            Nat>>::retf(Nat::s(Nat::s(Nat::s(Nat::o())))));
                })));
  }

  struct natParams {
    using ptr = Nat;

    static Nat zero() { return Nat::o(); }
  };

  static_assert(Params<natParams>);
  static std::optional<Nat>
  run(const Nat &fuel, const Itree<crane::obj, Sum<Run_error, Nat>> &t);
  static inline const bool is_three = []() -> bool {
    auto _cs = []() {
      auto _lit0 =
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))))))))))))))))))))))))));
      auto _lit1 =
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(std::move(_lit0)))))))))))))))))))))))))))))));
      auto _lit2 =
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(std::move(_lit1)))))))))))))))))))))))))))))));
      return run(
          Nat::s(
              Nat::s(Nat::s(Nat::s(Nat::s(
                  Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(std::move(_lit2))))))))))),
          run_bot<natParams, Nat>(prog<natParams>()));
    }();
    if (_cs.has_value()) {
      const Nat &n = *_cs;
      return n.eqb(Nat::s(Nat::s(Nat::s(Nat::o()))));
    } else {
      return false;
    }
  }();
};
