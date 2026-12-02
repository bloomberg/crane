#pragma once
/// @file
/// Crane bug: a `let`-bound helper whose body raises through a
/// subevent-polymorphic function (``raiseUB {E}
/// `{ubE -< E}``) is lifted with its event family generalised to a fresh template parameter, and the call site fills that parameter with the enclosing definition's type.
///
/// Observed (72fb02926), inside a `Context {Pa : Params}` section: template
/// \<typename _tcI0, typename T1\> static Itree\<T1, Nat\> _puts_body(const Nat
/// u) { // family generalised to T1 ... return ITree::template iter\<std::any,
/// Nat, std::pair\<Nat, Nat\>\>( ... Monad0::template ret\<Monad_itree,
/// ...\>(...) ...); // family erased, instance bare ... _puts_body\<_tcI0,
/// function_denotation\<typename _tcI0::ptr\>\>(a0) // T1 := the enclosing type
/// The let's annotation fixes the family (`top nat := itree AllE nat`), so
/// there is nothing to generalise; the helper should return
/// `Itree<AllE<...>, Nat>` and the call pass only `_tcI0`. Diagnostic: error:
/// no matching function for call to 'ret' (With a plain `Context {P : Type}`
/// instead of the class, the call is still `_puts_body<top<...>>` but the body
/// happens to compile.)
///
/// Reduced from Vellvm, `Semantics/Libraries.v` `puts_denotation`
/// (<tt>let puts_body (u_strptr : dvalue) : CFGtop dvalue := match \.\.\. | bad =\> raiseUB \.\.\. end in fun args =\> \.\.\. inr \<$\> puts_body char \.\.\.</tt>):
/// Vellvm's last three `ret` errors on 72fb02926
/// (`_puts_denotation_puts_body<_tcI0, function_denotation<...>>`).

#include "crane_fn.h"
#include "lazy.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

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

/// Empty_set is a datatype with no inhabitant
struct Empty_set {
  Empty_set() = delete;
};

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

  Nat pred() const {
    if (std::holds_alternative<Nat::O>(this->v())) {
      return *this;
    } else {
      const auto &[u] = std::get<Nat::S>(this->v());
      return *u;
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

/// Polymorphic lists and some operations
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Functor0 {
  template <Functor FunctorI, typename A, typename B, typename F0>
  static typename FunctorI::template F<B>
  fmap(F0 &&x, typename FunctorI::template F<A> x0);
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
/// Injection into the right component.
template <typename Obj, typename C> using Inr = crane::fn<C(Obj, Obj)>;
template <typename Obj, typename C> using ReSum = C;

struct CategoryOps {
  template <typename Obj, typename C>
  static C id_(const std::type_identity_t<Id_<Obj, C>> &id_0, const Obj &x);
  template <typename Obj, typename C>
  static C cat(const std::type_identity_t<Cat<Obj, C>> &cat0, const Obj &x,
               const Obj &x0, const Obj &x1, const C &x2, const C &x3);
  template <typename Obj, typename C, typename F0>
  static C inr_(F0 &&_x, const std::type_identity_t<Inr<Obj, C>> &inr0,
                const Obj &x, const Obj &x0);
  template <typename Obj, typename C>
  static C resum(const Obj &_x, const Obj &_x0, C reSum);
  /// The instance weights on ReSum_inl (8) and ReSum_inr (9) are so that, if
  /// you have a list `E +' E +' F` (associated to the right: `E +' (E +' F)`),
  /// then the first one will be picked for the inclusion `E -< E +' E +' F`.
  template <typename Obj, typename C>
  static ReSum<Obj, C> ReSum_id(const std::type_identity_t<Id_<Obj, C>> &id_0,
                                const Obj &a);
  template <typename Obj, typename C, typename F0>
    requires std::is_invocable_r_v<Obj, F0 &, const Obj &, const Obj &>
  static ReSum<Obj, C>
  ReSum_inr(F0 &&bif, const std::type_identity_t<Cat<Obj, C>> &h0,
            const std::type_identity_t<Inr<Obj, C>> &h3, const Obj &a,
            const Obj &b, const Obj &c0, C h4);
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

/// These are meant to be imported qualified, e.g., ITree::bind, ITree::trigger,
/// to avoid ambiguity with identifiers of the same name (some of which are
/// overloaded generalizations of these).
struct ITree {
  /// ITree::bind: monadic composition, tree substitution, sequencing of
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

  /// Functorial map (`fmap` in Haskell)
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
  template <typename CraneA0> using F = Itree<T1, CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static Itree<T1, CraneA1> fmap(crane::fn<CraneA1(CraneA0)> a0,
                                 Itree<T1, CraneA0> a1) {
    return ITree::template map<T1, CraneA0, CraneA1>(a0, a1);
  }
};

template <typename T1> struct Monad_itree {
  template <typename CraneA0> using m = Itree<T1, CraneA0>;

  template <typename CraneA0> static Itree<T1, CraneA0> ret(CraneA0 x) {
    return Itree<T1, CraneA0>::go(
        ItreeF<T1, CraneA0, Itree<T1, CraneA0>>::retf(std::move(x)));
  }

  static Itree<T1, crane::obj>
  bind0(Itree<T1, crane::obj> a0,
        crane::fn<Itree<T1, crane::obj>(crane::obj)> a1) {
    return ITree::template bind<T1, crane::obj, crane::obj>(a0, std::move(a1));
  }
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
  static crane::obj Inr_sum1(crane::obj x);
};

struct Subevent {
  template <typename E, typename F, typename T>
  static crane::rebind_t<F, T>
  subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h,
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

struct LiftedHelperFamilyGeneralised {
  struct ubE {
    // DATA
    Nat a0;

    // ACCESSORS
    ubE clone() const { return {a0}; }

    // CREATORS
    static ubE throwub(Nat a0) { return {std::move(a0)}; }
  };

  template <typename E, typename X>
  static Itree<E, X> raiseUB(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h,
                             const Nat &n) {
    return ITree::bind<E, Empty_set, X>(
        ITree::trigger<E, Empty_set>(Subevent::subevent<ubE, E, Empty_set>(
            std::move(h), ubE::throwub(n))),
        [](Empty_set) -> Itree<E, X> {
          throw std::logic_error("absurd case");
        });
  }

  using ptr = crane::obj;

  template <typename ptr> struct aE {
    // DATA
    ptr a0;

    // ACCESSORS
    aE<ptr> clone() const { return {a0}; }

    template <typename CraneU> operator aE<CraneU>() const { return {a0}; }

    // CREATORS
    static aE<ptr> a(ptr a0) { return {std::move(a0)}; }
  };

  template <typename ptr, typename X> using AllE = Sum1<aE<ptr>, ubE, X>;
  template <typename ptr, typename R>
  using top = Itree<AllE<ptr, crane::obj>, R>;
  template <typename ptr>
  using function_denotation = crane::fn<top<ptr, Sum<Nat, Nat>>(List<Nat>)>;

  template <Params ParamsI>
  static function_denotation<typename ParamsI::ptr> puts() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto resum_inr = crane::immortal(CategoryOps::ReSum_inr<
        crane::obj, crane::fn<crane::obj(crane::obj)>>(
        [](const auto &, const auto &) { return crane::obj(); },
        [](crane::obj, crane::obj, crane::obj, const auto &x,
           crane::fn<crane::obj(crane::obj)> x0) {
          return [=, x0 = std::move(x0)](crane::obj _x0) -> crane::obj {
            return Function::Cat_IFun(
                x, crane::any_cast<IFun<crane::obj, crane::obj>>(std::move(x0)),
                _x0);
          };
        },
        [](crane::obj, crane::obj) {
          return crane_erase_global<Function::Inr_sum1, crane::obj>();
        },
        crane::obj(),
        crane::obj(),
        crane::obj(),
        CategoryOps::ReSum_id<crane::obj, crane::fn<crane::obj(crane::obj)>>(
            [](crane::obj) {
              return crane_erase_global<Function::Id_IFun, crane::obj>();
            },
            crane::obj())));
    crane::fn<top<typename ParamsI::ptr, Nat>(Nat)> body =
        [=](const Nat &u) -> top<typename ParamsI::ptr, Nat> {
          if (std::holds_alternative<Nat::O>(u.v())) {
            return raiseUB<AllE<typename ParamsI::ptr, crane::obj>, Nat>(
                resum_inr, Nat::o());
          } else {
            const auto &[k] = std::get<Nat::S>(u.v());
            const Nat &k_value = *k;
            return ITree::iter<AllE<typename ParamsI::ptr, crane::obj>, Nat,
                               std::pair<Nat, Nat>>(
                [](std::pair<Nat,
                             Nat> pat)
                    -> Itree<AllE<typename ParamsI::ptr, crane::obj>, Sum<std::pair<Nat, Nat>, Nat>> {
                  auto [c0, off] = std::move(pat);
                  return c0.eqb(Nat::o())
                      ? Monad_itree<AllE<typename ParamsI::ptr,
                                         crane::obj>>::template ret<
                            Sum<std::pair<Nat, Nat>, Nat>>(
                            Sum<std::pair<Nat, Nat>, Nat>::inr(std::move(off)))
                      : Monad_itree<AllE<typename ParamsI::ptr,
                                         crane::obj>>::template ret<
                            Sum<std::pair<Nat, Nat>, Nat>>(
                            Sum<std::pair<Nat, Nat>, Nat>::inl(std::make_pair(
                                c0.pred(), Nat::s(std::move(off)))));
                },
                std::make_pair(k_value, Nat::o()));
          }
        };
    return [=, body = std::move(body)](const List<Nat> &args)
        -> top<typename ParamsI::ptr, Sum<Nat, Nat>> {
      if (std::holds_alternative<List<Nat>::Nil>(args.v())) {
        return Monad_itree<AllE<typename ParamsI::ptr,
                                crane::obj>>::template ret<Sum<Nat, Nat>>(
            Sum<Nat, Nat>::inl(Nat::o()));
      } else {
        const auto &[x, l] = std::get<List<Nat>::Cons>(args.v());
        const List<Nat> &l_value = *l;
        if (std::holds_alternative<List<Nat>::Nil>(l_value.v())) {
          return Functor_itree<AllE<typename ParamsI::ptr,
                                    crane::obj>>::template fmap<Nat,
                                                                Sum<Nat, Nat>>(
              [](const Nat &x0) { return Sum<Nat, Nat>::inr(x0); },
              body(x));
        } else {
          return Monad_itree<AllE<typename ParamsI::ptr,
                                  crane::obj>>::template ret<Sum<Nat, Nat>>(
              Sum<Nat, Nat>::inl(Nat::o()));
        }
      }
    };
  }

  struct natParams {
    using ptr = Nat;

    static Nat zero() { return Nat::o(); }
  };

  static_assert(Params<natParams>);
  static inline const top<natParams::ptr, Sum<Nat, Nat>> c =
      crane::any_cast<top<natParams::ptr, Sum<Nat, Nat>>>(puts<natParams>()(
          List<Nat>::cons(Nat::s(Nat::s(Nat::s(Nat::o()))), List<Nat>::nil())));
};

template <Functor FunctorI, typename A, typename B, typename F0>
typename FunctorI::template F<B>
Functor0::fmap(F0 &&x, typename FunctorI::template F<A> x0) {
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

template <typename Obj, typename C, typename F0>
C CategoryOps::inr_(F0 &&, const std::type_identity_t<Inr<Obj, C>> &inr0,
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

template <typename Obj, typename C, typename F0>
  requires std::is_invocable_r_v<Obj, F0 &, const Obj &, const Obj &>
ReSum<Obj, C>
CategoryOps::ReSum_inr(F0 &&bif, const std::type_identity_t<Cat<Obj, C>> &h0,
                       const std::type_identity_t<Inr<Obj, C>> &h3,
                       const Obj &a, const Obj &b, const Obj &c0, C h4) {
  return cat<Obj, C>(h0, a, b, bif(c0, b), resum<Obj, C>(a, b, std::move(h4)),
                     inr_<Obj, C>(bif, h3, c0, b));
}

template <typename E, typename F, typename T>
crane::rebind_t<F, T>
Subevent::subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h,
                   crane::rebind_t<E, T> x) {
  return crane_any_cast<crane::rebind_t<F, T>>(CategoryOps::resum(
      crane::obj(), crane::obj(), std::move(h))(std::move(x)));
}
