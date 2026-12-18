#pragma once
/// @file
/// Events of a nested sum as shared variants, injected through the erased
/// `ReSum` instances and dispatched by a `case_` of handlers: each event is
/// boxed into `crane::obj` on the way into the erased instance and read back at
/// its own type, or at the all-`crane::obj` instantiation the erased `case_`
/// reads it at, on the way out.
///
/// Fixed 2026-11-24: `interp`'s dictionaries were written as the bare
/// `MonadIter_itree` (the event argument `void1` erased dropped the whole
/// list), which no template accepts; they are `MonadIter_itree<crane::obj>`.
///
/// Open (diagnosed 2026-11-24): the program now compiles and throws
/// `std::bad_any_cast` at run time. The candidates are the casts of the
/// dispatch: `Case_sum1_Handler` reads its event with
/// `crane::any_cast<Sum1<crane::obj, crane::obj, crane::obj>>`, and each
/// `case_` step reads its handler with
/// `crane::any_cast<Handler<crane::obj, crane::obj>>`; under
/// `Set Crane SharedVariant` an event is boxed as itself (a counted word,
/// `crane::obj::viewed_as`), so a box of `Sum1<AE, Sum1<BE, CE, _>, _>` read at
/// the all-`crane::obj` instantiation is the likely mismatch. Not narrowed
/// further: lldb does not run here.

#include "crane_fn.h"
#include "crane_variant.h"
#include "lazy.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>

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
    I::bind0(std::declval<typename I::template m<crane::obj>>(),
             std::declval<
                 crane::fn<typename I::template m<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
};

/// `nat` is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in `nat` can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`.
struct Nat {
  // TYPES
  struct O {};

  struct S {
    crane::shared_box<Nat> a0;
  };

  using variant_t = crane::shared_variant<O, S>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Nat() {}

  explicit Nat(O _v) : v_(_v) {}

  explicit Nat(S _v) : v_(std::move(_v)) {}

  static Nat o() { return Nat(O{}); }

  static Nat s(Nat a0) {
    return Nat(S{crane::shared_box<Nat>::make(std::move(a0))});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  bool eqb(const Nat &m) const {
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (const auto *s = crane::get_if<S>(&cur->v())) {
      const auto &[n_] = *s;
      if (crane::holds_alternative<O>(cur_m->v())) {
        return false;
      }
      const auto &[m_] = crane::get<S>(cur_m->v());
      cur = n_.get();
      cur_m = m_.get();
    }
    if (crane::holds_alternative<O>(cur_m->v())) {
      return true;
    }
    return false;
  }

  Nat mul(const Nat &m) const {
    const Nat *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const Nat *_self;
    };

    struct _after_mul {};

    using _frame = std::variant<_call, _after_mul>;
    Nat _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (crane::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(crane::get<_call>(_popped));
        _stack.pop_back();
        if (crane::holds_alternative<O>(_self->v())) {
          _result = Nat::o();
        } else {
          const auto &[p] = crane::get<S>(_self->v());
          _stack.emplace_back(_after_mul{});
          _stack.emplace_back(_call{p.get()});
        }
      } else {
        _stack.pop_back();
        _result = m.add(std::move(_result));
      }
    }
    return _result;
  }

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    crane::shared_box<Nat> *_write = nullptr;
    const Nat *cur = this;
    while (const auto *s = crane::get_if<S>(&cur->v())) {
      const auto &[p] = *s;
      auto _cell = S(nullptr);
      Nat &_node =
          _write ? *(*_write = crane::shared_box<Nat>::make(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &crane::get<S>(_node.v_mut()).a0;
      cur = p.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = crane::shared_box<Nat>::make(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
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

  using variant_t = crane::shared_variant<Inl, Inr>;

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
          if (crane::holds_alternative<typename Sum<U0, U1>::Inl>(_other.v())) {
            const auto &[a0] =
                crane::get<typename Sum<U0, U1>::Inl>(_other.v());
            return Inl{[&]() -> A {
              if constexpr (crane_convertible<A, const U0 &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] =
                crane::get<typename Sum<U0, U1>::Inr>(_other.v());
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

struct Monad0 {
  template <Monad MonadI, typename T>
  static typename MonadI::template m<T> ret(const T &x);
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
  static C inl_(F &&_x, const std::type_identity_t<Inl<Obj, C>> &inl0,
                const Obj &x, const Obj &x0);
  template <typename Obj, typename C, typename F>
  static C inr_(F &&_x, const std::type_identity_t<Inr<Obj, C>> &inr0,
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

  using variant_t = crane::shared_variant<Inl1, Inr1>;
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
          if (crane::holds_alternative<typename Sum1<U0, U1, U2>::Inl1>(
                  _other.v())) {
            const auto &[a0] =
                crane::get<typename Sum1<U0, U1, U2>::Inl1>(_other.v());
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
                crane::get<typename Sum1<U0, U1, U2>::Inr1>(_other.v());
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

/// The name of the category.
template <typename E, typename F> using IFun = crane::fn<F(E)>;

struct Function {
  /// The identity function.
  static crane::obj Id_IFun(crane::obj e);
  /// Function composition.
  static crane::obj Cat_IFun(const IFun<crane::obj, crane::obj> &f1,
                             const IFun<crane::obj, crane::obj> &f2,
                             crane::obj e);
  static crane::obj Inl_sum1(crane::obj x);
  static crane::obj Inr_sum1(crane::obj x);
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

  using variant_t = crane::shared_variant<RetF, TauF, VisF>;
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
          if (crane::holds_alternative<typename ItreeF<U0, U1, U2>::RetF>(
                  _other.v())) {
            const auto &[r] =
                crane::get<typename ItreeF<U0, U1, U2>::RetF>(_other.v());
            return RetF{[&]() -> R {
              if constexpr (crane_convertible<R, const U1 &>) {
                return crane_convert<R>(r);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else if (
              crane::holds_alternative<typename ItreeF<U0, U1, U2>::TauF>(
                  _other.v())) {
            const auto &[t] =
                crane::get<typename ItreeF<U0, U1, U2>::TauF>(_other.v());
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
                crane::get<typename ItreeF<U0, U1, U2>::VisF>(_other.v());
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
                           crane::get<typename Itree<U0, U1>::Go>(_other.v());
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
    const auto &[observe_] = crane::get<Go>(this->v());
    return observe_;
  }

  /// We wrap the primitive projection `observe_` in a function `observe`.
  ItreeF<E, R, Itree<E, R>> observe() const && {
    const auto &[observe_] = crane::get<Go>(this->v());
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
    if (crane::holds_alternative<typename ItreeF<E, T, Itree<E, T>>::RetF>(
            _sv.v())) {
      const auto &[r] =
          crane::get<typename ItreeF<E, T, Itree<E, T>>::RetF>(_sv.v());
      return k(r);
    } else if (
        crane::holds_alternative<typename ItreeF<E, T, Itree<E, T>>::TauF>(
            _sv.v())) {
      const auto &[t] =
          crane::get<typename ItreeF<E, T, Itree<E, T>>::TauF>(_sv.v());
      return Itree<E, U>::lazy_(
          [=, k = std::move(k)]() mutable -> typename Itree<E, U>::Go {
            return {ItreeF<E, U, Itree<E, U>>::tauf(
                subst<E, T, U>(std::move(k), t))};
          });
    } else {
      const auto &[e, h] =
          crane::get<typename ItreeF<E, T, Itree<E, T>>::VisF>(_sv.v());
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
          if (crane::holds_alternative<typename Sum<I, R>::Inl>(lr.v())) {
            return Itree<E, R>::lazy_([=, lr = lr,
                                       step = step]() mutable -> typename Itree<
                E, R>::Go {
              const auto &[l] = crane::get<typename Sum<I, R>::Inl>(lr.v());
              return {ItreeF<E, R, Itree<E, R>>::tauf(iter<E, R, I>(step, l))};
            });
          } else {
            const auto &[r] = crane::get<typename Sum<I, R>::Inr>(lr.v());
            return Itree<E, R>::go(ItreeF<E, R, Itree<E, R>>::retf(r));
          }
        });
  }

  /// Functorial map (`fmap` in Haskell).
  template <typename E, typename R, typename S>
  static Itree<E, S> map(const std::type_identity_t<crane::fn<S(R)>> &f,
                         const Itree<E, R> &t) {
    return bind<E, R, S>(t, [=, f = f](const R &x) {
      return Itree<E, S>::go(ItreeF<E, S, Itree<E, S>>::retf(f(x)));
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

template <typename T1> struct Functor_itree {
  template <typename A0> using F = Itree<T1, A0>;

  template <typename A0, typename A1>
  static Itree<T1, A1> fmap(crane::fn<A1(A0)> a0, Itree<T1, A0> a1) {
    return ITree::template map<T1, A0, A1>(a0, a1);
  }
};

template <typename T1> struct Monad_itree {
  template <typename A0> using m = Itree<T1, A0>;

  template <typename A0> static Itree<T1, A0> ret(A0 x) {
    return Itree<T1, A0>::go(ItreeF<T1, A0, Itree<T1, A0>>::retf(std::move(x)));
  }

  static Itree<T1, crane::obj>
  bind0(Itree<T1, crane::obj> a0,
        crane::fn<Itree<T1, crane::obj>(crane::obj)> a1) {
    return ITree::template bind<T1, crane::obj, crane::obj>(a0, std::move(a1));
  }
};

template <typename T1> struct MonadIter_itree {
  template <typename A0> using M = Itree<T1, A0>;

  template <typename A0, typename A1>
  static Itree<T1, A0> iter(crane::fn<Itree<T1, Sum<A1, A0>>(A1)> a0, A1 a1) {
    return ITree::template iter<T1, A0, A1>(a0, a1);
  }
};

struct Subevent {
  template <typename E, typename F, typename T>
  static crane::rebind_t<F, T>
  subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h,
           crane::rebind_t<E, T> x);
};

struct Interp {
  /// An event handler `E ~> M` defines a monad morphism `itree E ~> M` for any
  /// monad `M` with a loop operator.
  template <MonadIter MonadIterI, Monad MonadI, Functor FunctorI, typename E,
            typename T, typename F>
  static typename MonadIterI::template M<T> interp(F &&h, const Itree<E, T> &x);
};

struct Handler_Mod {
  /// Case analysis on sums of events.
  template <typename E, typename F, typename G, typename T, typename H,
            typename I>
  static Itree<G, T> case_(H &&f, I &&g, const Sum1<E, F, T> &ab) {
    if (crane::holds_alternative<typename Sum1<E, F, T>::Inl1>(ab.v())) {
      const auto &[a] = crane::get<typename Sum1<E, F, T>::Inl1>(ab.v());
      return f(std::type_identity<T>{}, a);
    } else {
      const auto &[b] = crane::get<typename Sum1<E, F, T>::Inr1>(ab.v());
      return g(std::type_identity<T>{}, b);
    }
  }
};

template <typename E, typename F>
using Handler = crane::fn<Itree<F, crane::obj>(E)>;
Itree<crane::obj, crane::obj>
Case_sum1_Handler(const Handler<crane::obj, crane::obj> &x,
                  const Handler<crane::obj, crane::obj> &x0, crane::obj x1);

struct SharedEventSubevent {
  enum class AE { GETA };

  struct bE {
    // DATA
    Nat a0;

    // ACCESSORS
    bE clone() const { return {a0}; }

    // CREATORS
    static bE getb(Nat a0) { return {std::move(a0)}; }

    template <typename T> Itree<crane::obj, T> h_b(const Nat &k) const {
      const auto &[n] = *this;
      return Itree<crane::obj, T>::go(
          ItreeF<crane::obj, T, Itree<crane::obj, T>>::retf(n.mul(k)));
    }
  };

  struct cE {
    // DATA
    Nat a0;

    // ACCESSORS
    cE clone() const { return {a0}; }

    // CREATORS
    static cE getc(Nat a0) { return {std::move(a0)}; }

    template <typename T> Itree<crane::obj, T> h_c(const Nat &k) const {
      const auto &[n] = *this;
      return Itree<crane::obj, T>::go(
          ItreeF<crane::obj, T, Itree<crane::obj, T>>::retf(n.eqb(k)));
    }
  };

  template <typename X> using E = Sum1<AE, Sum1<bE, cE, crane::obj>, X>;
  static inline const Itree<E<crane::obj>, Nat> prog = []() {
    return crane::immortal(ITree::bind<E<crane::obj>, Nat, Nat>(
        ITree::trigger<E<crane::obj>, Nat>(Subevent::subevent<
            AE, Sum1<AE, Sum1<bE, cE, crane::obj>, crane::obj>, Nat>(
            CategoryOps::ReSum_inl<crane::obj,
                                   crane::fn<crane::obj(crane::obj)>>(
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
                [](crane::obj, crane::obj) {
                  return crane_erase_global<Function::Inl_sum1, crane::obj>();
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
            AE::GETA)),
        [](const Nat &a) {
          // Built on the first call and immortal: every thread reads it without
          // touching its counts.
          static const auto resum_inr = crane::immortal(CategoryOps::ReSum_inr<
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
              [](crane::obj, crane::obj) {
                return crane_erase_global<Function::Inr_sum1, crane::obj>();
              },
              crane::obj(),
              crane::obj(),
              crane::obj(),
              CategoryOps::ReSum_inr<crane::obj,
                                     crane::fn<crane::obj(crane::obj)>>(
                  [](const auto &, const auto &) { return crane::obj(); },
                  [](crane::obj, crane::obj, crane::obj, const auto &x,
                     crane::fn<crane::obj(crane::obj)> x0) {
                    return [=, x0 = std::move(x0)](crane::obj _x0)
                        -> crane::obj {
                      return Function::Cat_IFun(
                          x, crane::any_cast<IFun<crane::obj, crane::obj>>(
                                 std::move(x0)),
                          _x0);
                    };
                  },
                  [](crane::obj, crane::obj) {
                    return crane_erase_global<Function::Inr_sum1, crane::obj>();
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
                      crane::obj()))));
          static const auto resum_inr_1 =
              crane::immortal(CategoryOps::ReSum_inr<
                  crane::obj, crane::fn<crane::obj(crane::obj)>>(
                  [](const auto &, const auto &) { return crane::obj(); },
                  [](crane::obj, crane::obj, crane::obj, const auto &x,
                     crane::fn<crane::obj(crane::obj)> x0) {
                    return [=, x0 = std::move(x0)](crane::obj _x0)
                        -> crane::obj {
                      return Function::Cat_IFun(
                          x, crane::any_cast<IFun<crane::obj, crane::obj>>(
                                 std::move(x0)),
                          _x0);
                    };
                  },
                  [](crane::obj, crane::obj) {
                    return crane_erase_global<Function::Inr_sum1, crane::obj>();
                  },
                  crane::obj(),
                  crane::obj(),
                  crane::obj(),
                  CategoryOps::ReSum_inl<crane::obj,
                                         crane::fn<crane::obj(crane::obj)>>(
                      [](const auto &, const auto &) { return crane::obj(); },
                      [](crane::obj, crane::obj, crane::obj, const auto &x,
                         crane::fn<crane::obj(crane::obj)> x0) {
                        return [=, x0 = std::move(x0)](crane::obj _x0)
                            -> crane::obj {
                          return Function::Cat_IFun(
                              x, crane::any_cast<IFun<crane::obj, crane::obj>>(
                                     std::move(x0)),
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
                          crane::obj()))));
          return ITree::bind<E<crane::obj>, Nat, Nat>(
              ITree::trigger<E<crane::obj>, Nat>(Subevent::subevent<
                  bE, Sum1<AE, Sum1<bE, cE, crane::obj>, crane::obj>, Nat>(
                  resum_inr_1, bE::getb(a))),
              [=, a = a](Nat b) {
                return ITree::bind<E<crane::obj>, bool, Nat>(
                    ITree::trigger<E<crane::obj>, bool>(Subevent::subevent<
                        cE, Sum1<AE, Sum1<bE, cE, crane::obj>, crane::obj>,
                        bool>(resum_inr, cE::getc(b))),
                    [=, a = a](bool c) {
                      return Itree<E<crane::obj>, Nat>::go(ItreeF<
                          E<crane::obj>, Nat, Itree<E<crane::obj>, Nat>>::retf(
                          c ? a.add(b) : Nat::o()));
                    });
              });
        }));
  }();

  template <typename T> static Itree<crane::obj, T> h_a(AE) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto k =
        crane::immortal(ItreeF<crane::obj, T, Itree<crane::obj, T>>::retf(
            Nat::s(Nat::s(Nat::s(Nat::o())))));
    return Itree<crane::obj, T>::go(k);
  }

  static inline const Itree<crane::obj, Nat> run = []() {
    return crane::immortal(Interp::interp<
        MonadIter_itree<crane::obj>, Monad_itree<crane::obj>,
        Functor_itree<crane::obj>,
        Sum1<AE, Sum1<bE, cE, crane::obj>, crane::obj>, Nat>(
        []<typename T>(std::type_identity<T>, const auto &x) {
          // Built on the first call and immortal: every thread reads it without
          // touching its counts.
          static const auto case_1 = crane::immortal(CategoryOps::case_<
              crane::obj, crane::fn<Itree<crane::obj, crane::obj>(crane::obj)>>(
              [](const auto &, const auto &) { return crane::obj(); },
              [](crane::obj, crane::obj, crane::obj, const auto &x0,
                 crane::fn<Itree<crane::obj, crane::obj>(crane::obj)> x1) {
                return [=, x1 = std::move(x1)](crane::obj _x0)
                    -> Itree<crane::obj, crane::obj> {
                  return Case_sum1_Handler(
                      x0, crane::any_cast<Handler<crane::obj, crane::obj>>(
                              std::move(x1)),
                      _x0);
                };
              },
              crane::obj(),
              crane::obj(),
              crane::obj(),
              crane_erase_fn<Itree<crane::obj, crane::obj>>(
                  [](const AE &a0) -> Itree<crane::obj, crane::obj> {
                    return h_a<crane::obj>(crane_convert<AE>(a0));
                  }),
              CategoryOps::case_<
                  crane::obj,
                  crane::fn<Itree<crane::obj, crane::obj>(crane::obj)>>(
                  [](const auto &, const auto &) { return crane::obj(); },
                  [](crane::obj, crane::obj, crane::obj, const auto &x0,
                     crane::fn<Itree<crane::obj, crane::obj>(crane::obj)> x1) {
                    return [=, x1 = std::move(x1)](crane::obj _x0)
                        -> Itree<crane::obj, crane::obj> {
                      return Case_sum1_Handler(
                          x0, crane::any_cast<Handler<crane::obj, crane::obj>>(
                                  std::move(x1)),
                          _x0);
                    };
                  },
                  crane::obj(),
                  crane::obj(),
                  crane::obj(),
                  crane_erase_fn<Itree<crane::obj, crane::obj>>([]() {
                    auto _pa0 = Nat::s(Nat::s(Nat::o()));
                    return [=](bE _x0) -> Itree<crane::obj, crane::obj> {
                      return _x0.template h_b<crane::obj>(_pa0);
                    };
                  }()),
                  crane_erase_fn<Itree<crane::obj, crane::obj>>([]() {
                    auto _pa0 = Nat::s(
                        Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))));
                    return [=](cE _x0) -> Itree<crane::obj, crane::obj> {
                      return _x0.template h_c<crane::obj>(_pa0);
                    };
                  }()))));
          return case_1(x);
        },
        prog));
  }();
  /// `SharedEventSubevent::run` with at most @p n silent steps taken.
  static std::optional<Nat> burn(const Nat &n, const Itree<crane::obj, Nat> &t);
  static inline const std::optional<Nat> result = []() {
    auto _lit0 =
        Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))))))))))))))))))))))))));
    auto _lit1 =
        Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(std::move(_lit0)))))))))))))))))))))))))))))));
    auto _lit2 =
        Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(std::move(_lit1)))))))))))))))))))))))))))))));
    return crane::immortal(
        burn(
            Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(
                Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(std::move(_lit2))))))))))),
            run));
  }();
  static inline const bool ok = []() -> bool {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto nat_9 = crane::immortal(Nat::s(Nat::s(
        Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))))));
    if (result.has_value()) {
      const Nat &n = *result;
      return n.eqb(nat_9);
    } else {
      return false;
    }
  }();
};

template <Functor FunctorI, typename A, typename B, typename F>
typename FunctorI::template F<B>
Functor0::fmap(F &&x, typename FunctorI::template F<A> x0) {
  return FunctorI::template fmap<A, B>(x, std::move(x0));
}

template <Monad MonadI, typename T>
typename MonadI::template m<T> Monad0::ret(const T &x) {
  return MonadI::template ret<T>(x);
}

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
C CategoryOps::inl_(F &&, const std::type_identity_t<Inl<Obj, C>> &inl0,
                    const Obj &x, const Obj &x0) {
  return inl0(x, x0);
}

template <typename Obj, typename C, typename F>
C CategoryOps::inr_(F &&, const std::type_identity_t<Inr<Obj, C>> &inr0,
                    const Obj &x, const Obj &x0) {
  return inr0(x, x0);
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

template <MonadIter MonadIterI, typename R, typename I, typename F>
typename MonadIterI::template M<R> Basics::iter(F &&x, const I &x0) {
  return MonadIterI::template iter<R, I>(x, x0);
}

template <typename E, typename F, typename T>
crane::rebind_t<F, T>
Subevent::subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h,
                   crane::rebind_t<E, T> x) {
  return crane_any_cast<crane::rebind_t<F, T>>(CategoryOps::resum(
      crane::obj(), crane::obj(), std::move(h))(std::move(x)));
}

template <MonadIter MonadIterI, Monad MonadI, Functor FunctorI, typename E,
          typename T, typename F>
typename MonadIterI::template M<T> Interp::interp(F &&h, const Itree<E, T> &x) {
  return MonadIterI::template iter<T, Itree<E, T>>(
      [=](const Itree<E,
                      T> &t)
          -> typename MonadIterI::template M<Sum<Itree<E, T>, T>> {
        auto &&_sv = t.observe();
        if (crane::holds_alternative<typename ItreeF<E, T, Itree<E, T>>::RetF>(
                _sv.v())) {
          const auto &[r] =
              crane::get<typename ItreeF<E, T, Itree<E, T>>::RetF>(_sv.v());
          return MonadI::template ret<Sum<Itree<E, T>, T>>(
              Sum<Itree<E, T>, T>::inr(r));
        } else if (
            crane::holds_alternative<typename ItreeF<E, T, Itree<E, T>>::TauF>(
                _sv.v())) {
          const auto &[t0] =
              crane::get<typename ItreeF<E, T, Itree<E, T>>::TauF>(_sv.v());
          return MonadI::template ret<Sum<Itree<E, T>, T>>(
              Sum<Itree<E, T>, T>::inl(t0));
        } else {
          const auto &[e, k] =
              crane::get<typename ItreeF<E, T, Itree<E, T>>::VisF>(_sv.v());
          return FunctorI::template fmap<crane::obj, Sum<Itree<E, T>, T>>(
              [=, k = k](const auto &x0) {
                return Sum<Itree<E, T>, T>::inl(k(x0));
              },
              h(std::type_identity<crane::obj>{}, e));
        }
      },
      x);
}
