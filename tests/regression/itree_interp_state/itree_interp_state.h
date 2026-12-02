#pragma once
/// @file
/// Crane bug (runtime): ITree's `interp_state` is extracted as a stub that
/// throws.
///
/// ITree/Events/State.v: Definition interp_state {E M S} {FM : Functor M} {MM :
/// Monad M} {IM : MonadIter M} (h : E ~\> stateT S M) : itree E ~\> stateT S M
/// := interp h. Observed (post-a5d6c442b HEAD): template \<Monad _tcI0, Functor
/// _tcI1, typename T1, typename T3, typename T4, typename F1\> Monads::template
/// stateT\<T3, _tcI0::template m, T4\>
/// State::interp_state(std::type_identity_t\<MonadIter\<_tcI0::template m\>\>,
/// F1 \&\&, Itree\<T1, T4\>) { return [](const T3 \&) -\> typename
/// _tcI0::template m\<std::pair\<T3, T4\>\> { throw
/// std::logic_error("untranslatable curried proof term"); }; } It compiles, and
/// throws when run: libc++abi: terminating due to uncaught exception of type
/// std::logic_error: untranslatable curried proof term `interp h` here is
/// `interp` at the monad `stateT S M`, whose Monad/MonadIter dictionaries are
/// built from `M`'s (ExtLib-style `Monad_stateT`); the body is a partial
/// application returning a function of the state.
///
/// Reduced from Vellvm: the compiled interpreter (the first time the vanilla
/// artifact compiled with zero errors) gets past startup and dies here, in
/// `InterpretationStack.interp_mcfg` =
/// `interp_state interp_vellvm_h (interp_intrinsics t) s`.

#include "crane_fn.h"
#include "lazy.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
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
    I::template bind<crane::obj, crane::obj>(
        std::declval<typename I::template m<crane::obj>>(),
        std::declval<crane::fn<typename I::template m<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
};

struct Function {
  /// The identity function.
  static crane::obj Id_IFun(crane::obj e);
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

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[p] = std::get<Nat::S>(_sv.v());
        auto _cell = Nat::S(nullptr);
        Nat &_node =
            _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Nat::S>(_node.v_mut()).a0;
        cur = p.get();
        continue;
      }
    }
    return std::move(*_root);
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

struct Functor0 {
  template <Functor FunctorI, typename A, typename B, typename F0>
  static typename FunctorI::template F<B>
  fmap(F0 &&x, typename FunctorI::template F<A> x0);
};

struct Monad0 {
  template <Monad MonadI, typename T>
  static typename MonadI::template m<T> ret(const T &x);
  template <Monad MonadI, typename T, typename U, typename F1>
  static typename MonadI::template m<U> bind(typename MonadI::template m<T> x,
                                             F1 &&x0);
};

/// The identity morphism for the object `a : obj` is written `id_ a`.
template <typename Obj, typename C> using Id_ = crane::fn<C(Obj)>;
template <typename Obj, typename C> using ReSum = C;

struct CategoryOps {
  template <typename Obj, typename C>
  static C id_(const std::type_identity_t<Id_<Obj, C>> &id_0, const Obj &x);
  template <typename Obj, typename C>
  static C resum(const Obj &_x, const Obj &_x0, C reSum);
  /// The instance weights on ReSum_inl (8) and ReSum_inr (9) are so that, if
  /// you have a list `E +' E +' F` (associated to the right: `E +' (E +' F)`),
  /// then the first one will be picked for the inclusion `E -< E +' E +' F`.
  template <typename Obj, typename C>
  static ReSum<Obj, C> ReSum_id(const std::type_identity_t<Id_<Obj, C>> &id_0,
                                const Obj &a);
};

/// The name of the category.
template <typename E, typename F> using IFun = crane::fn<F(E)>;

struct Monads {
  template <typename S, template <typename> class M, typename A>
  using stateT = crane::fn<M<std::pair<S, A>>(S)>;

  template <Functor FunctorI, typename T1> struct Functor_stateT {
    template <typename CraneA0>
    using F =
        crane::fn<typename FunctorI::template F<std::pair<T1, CraneA0>>(T1)>;

    template <typename CraneA0, typename CraneA1>
    static crane::fn<typename FunctorI::template F<std::pair<T1, CraneA1>>(T1)>
    fmap(crane::fn<CraneA1(CraneA0)> f, crane::fn<typename FunctorI::template F<
                                            std::pair<T1, CraneA0>>(T1)> run0) {
      return [=, f = std::move(f), run0 = std::move(run0)](const T1 &s) {
        return FunctorI::template fmap<std::pair<T1, CraneA0>,
                                       std::pair<T1, CraneA1>>(
            [=, f = f](const std::pair<T1, CraneA0> &sa) {
              return std::make_pair(sa.first, f(sa.second));
            },
            run0(s));
      };
    }
  };

  template <Monad MonadI, typename T1> struct Monad_stateT {
    template <typename CraneA0>
    using m =
        crane::fn<typename MonadI::template m<std::pair<T1, CraneA0>>(T1)>;

    template <typename CraneA0>
    static crane::fn<typename MonadI::template m<std::pair<T1, CraneA0>>(T1)>
    ret(CraneA0 a) {
      return [=, a = std::move(a)](const T1 &s) {
        return MonadI::template ret<std::pair<T1, CraneA0>>(
            std::make_pair(s, a));
      };
    }

    template <typename CraneA0, typename CraneA1>
    static crane::fn<typename MonadI::template m<std::pair<T1, CraneA1>>(T1)>
    bind(
        crane::fn<typename MonadI::template m<std::pair<T1, CraneA0>>(T1)> t,
        crane::fn<crane::fn<
            typename MonadI::template m<std::pair<T1, CraneA1>>(T1)>(CraneA0)> k) {
      return [=, k = std::move(k), t = std::move(t)](const T1 &s) {
        return MonadI::template bind<std::pair<T1, CraneA0>,
                                     std::pair<T1, CraneA1>>(
            t(s), [=, k = k](const std::pair<T1, CraneA0> &sa) {
              return crane::apply2(k, sa.second, sa.first);
            });
      };
    }
  };
};

/// iter: A primitive for general recursion. Iterate a function updating an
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

template <MonadIter MonadIterI, typename R, typename I, typename F0>
typename MonadIterI::template M<R> iter(F0 &&x, const I &x0) {
  return MonadIterI::template iter<R, I>(x, x0);
}

template <Monad _tcI0, MonadIter _tcI1, typename T1> struct MonadIter_stateT0 {
  template <typename CraneA0> using m = typename _tcI0::template m<CraneA0>;
  template <typename CraneA0>
  using M = typename Monads::template stateT<T1, _tcI1::template M, CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static typename Monads::template stateT<T1, _tcI1::template M, CraneA0> iter(
      crane::fn<
          typename Monads::template stateT<T1, _tcI1::template M,
                                           Sum<CraneA1, CraneA0>>(CraneA1)> step,
      CraneA1 i) {
    return [=, i = std::move(i), step = std::move(step)](const T1 &s) {
      return _tcI1::template iter<std::pair<T1, CraneA0>,
                                  std::pair<T1, CraneA1>>(
          [=, step = step](const std::pair<T1, CraneA1> &si) {
            const T1 &s0 = si.first;
            const CraneA1 &i0 = si.second;
            return _tcI0::template bind<
                std::pair<T1, Sum<CraneA1, CraneA0>>,
                Sum<std::pair<T1, CraneA1>, std::pair<T1, CraneA0>>>(
                crane::apply2(step, i0, s0),
                [](const std::pair<T1, Sum<CraneA1, CraneA0>> &si_) {
                  return _tcI0::template ret<
                      Sum<std::pair<T1, CraneA1>, std::pair<T1, CraneA0>>>(
                      [&]() {
                        auto &&_sv = si_.second;
                        if (std::holds_alternative<
                                typename Sum<CraneA1, CraneA0>::Inl>(_sv.v())) {
                          const auto &[i_] =
                              std::get<typename Sum<CraneA1, CraneA0>::Inl>(
                                  _sv.v());
                          return Sum<std::pair<T1, CraneA1>,
                                     std::pair<T1, CraneA0>>::inl(
                              std::make_pair(si_.first, i_));
                        } else {
                          const auto &[r] =
                              std::get<typename Sum<CraneA1, CraneA0>::Inr>(
                                  _sv.v());
                          return Sum<std::pair<T1, CraneA1>,
                                     std::pair<T1, CraneA0>>::inr(
                              std::make_pair(si_.first, r));
                        }
                      }());
                });
          },
          std::make_pair(s, i));
    };
  }
};

struct Subevent {
  template <typename E, typename F, typename T>
  static crane::rebind_t<F, T>
  subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h0,
           crane::rebind_t<E, T> x);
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

  template <typename CraneA0, typename CraneA1>
  static Itree<T1, CraneA1> bind(Itree<T1, CraneA0> a0,
                                 crane::fn<Itree<T1, CraneA1>(CraneA0)> a1) {
    return ITree::template bind<T1, CraneA0, CraneA1>(a0, std::move(a1));
  }
};

template <typename T1> struct MonadIter_itree {
  template <typename CraneA0> using M = Itree<T1, CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static Itree<T1, CraneA0>
  iter(crane::fn<Itree<T1, Sum<CraneA1, CraneA0>>(CraneA1)> a0, CraneA1 a1) {
    return ITree::template iter<T1, CraneA0, CraneA1>(a0, a1);
  }
};

struct Interp {
  /// An event handler `E ~> M` defines a monad morphism `itree E ~> M` for any
  /// monad `M` with a loop operator.
  template <MonadIter MonadIterI, Monad MonadI, Functor FunctorI, typename E,
            typename T, typename F0>
  static typename MonadIterI::template M<T> interp(F0 &&h0,
                                                   const Itree<E, T> &x);
};

struct State {
  /// @tparam _tcI0 instance of class MonadIter
  /// @tparam _tcI1 instance of class Monad
  /// @tparam _tcI2 instance of class Functor
  template <MonadIter _tcI0, Monad _tcI1, Functor _tcI2, typename T1,
            typename T3, typename T4, typename F0>
  static Monads::stateT<T3, _tcI0::template M, T4>
  interp_state(F0 &&h0, Itree<T1, T4> x);
};

struct ItreeInterpState {
  enum class GetE { GET };

  struct noE {
    noE() = delete;
  };

  static inline const Itree<GetE, Nat> prog = []() {
    return ITree::bind<GetE, Nat, Nat>(
        ITree::trigger<GetE, Nat>(Subevent::subevent<GetE, GetE, Nat>(
            CategoryOps::ReSum_id<crane::obj,
                                  crane::fn<crane::obj(crane::obj)>>(
                [](crane::obj) {
                  return crane_erase_global<Function::Id_IFun, crane::obj>();
                },
                crane::obj()),
            GetE::GET)),
        [](const Nat &x) {
          // Built on the first call and immortal: every thread reads it without
          // touching its counts.
          static const auto resum_id = crane::immortal(CategoryOps::ReSum_id<
              crane::obj, crane::fn<crane::obj(crane::obj)>>(
              [](crane::obj) {
                return crane_erase_global<Function::Id_IFun, crane::obj>();
              },
              crane::obj()));
          return ITree::bind<GetE, Nat, Nat>(
              ITree::trigger<GetE, Nat>(
                  Subevent::subevent<GetE, GetE, Nat>(resum_id, GetE::GET)),
              [=, x = x](Nat y) {
                return Itree<GetE, Nat>::go(
                    ItreeF<GetE, Nat, Itree<GetE, Nat>>::retf(
                        x.add(std::move(y))));
              });
        });
  }();
  template <typename CraneTcArg>
  using crane_carrier_tc_73ef07e9f18b86f9 = Itree<noE, CraneTcArg>;

  template <typename T1>
  static Monads::stateT<Nat, crane_carrier_tc_73ef07e9f18b86f9, T1> h(GetE) {
    return [](const Nat &s) {
      return Itree<noE, std::pair<Nat, T1>>::go(
          ItreeF<noE, std::pair<Nat, T1>, Itree<noE, std::pair<Nat, T1>>>::retf(
              std::make_pair(Nat::s(s), s)));
    };
  }

  static inline const Itree<noE, std::pair<Nat, Nat>> out =
      State::interp_state<MonadIter_itree<noE>, Monad_itree<noE>,
                          Functor_itree<noE>, GetE, Nat, Nat>(
          []<typename T>(std::type_identity<T>,
                         GetE x)
              -> Monads::stateT<Nat, crane_carrier_tc_73ef07e9f18b86f9, T> {
            return h<T>(x);
          },
          prog)(Nat::s(Nat::o()));
  static std::optional<std::pair<Nat, Nat>>
  run(const Nat &fuel, const Itree<noE, std::pair<Nat, Nat>> &t);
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
          out);
    }();
    if (_cs.has_value()) {
      const std::pair<Nat, Nat> &p = *_cs;
      const auto &[_, n] = p;
      return n.eqb(Nat::s(Nat::s(Nat::s(Nat::o()))));
    } else {
      return false;
    }
  }();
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

template <Monad MonadI, typename T, typename U, typename F1>
typename MonadI::template m<U> Monad0::bind(typename MonadI::template m<T> x,
                                            F1 &&x0) {
  return MonadI::template bind<T, U>(std::move(x), x0);
}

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
Subevent::subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h0,
                   crane::rebind_t<E, T> x) {
  return crane_any_cast<crane::rebind_t<F, T>>(CategoryOps::resum(
      crane::obj(), crane::obj(), std::move(h0))(std::move(x)));
}

template <MonadIter MonadIterI, Monad MonadI, Functor FunctorI, typename E,
          typename T, typename F0>
typename MonadIterI::template M<T> Interp::interp(F0 &&h0,
                                                  const Itree<E, T> &x) {
  return MonadIterI::template iter<T, Itree<E, T>>(
      [=](const Itree<E,
                      T> &t)
          -> typename MonadIterI::template M<Sum<Itree<E, T>, T>> {
        auto &&_sv = t.observe();
        if (std::holds_alternative<typename ItreeF<E, T, Itree<E, T>>::RetF>(
                _sv.v())) {
          const auto &[r] =
              std::get<typename ItreeF<E, T, Itree<E, T>>::RetF>(_sv.v());
          return MonadI::template ret<Sum<Itree<E, T>, T>>(
              Sum<Itree<E, T>, T>::inr(r));
        } else if (
            std::holds_alternative<typename ItreeF<E, T, Itree<E, T>>::TauF>(
                _sv.v())) {
          const auto &[t0] =
              std::get<typename ItreeF<E, T, Itree<E, T>>::TauF>(_sv.v());
          return MonadI::template ret<Sum<Itree<E, T>, T>>(
              Sum<Itree<E, T>, T>::inl(t0));
        } else {
          const auto &[e, k] =
              std::get<typename ItreeF<E, T, Itree<E, T>>::VisF>(_sv.v());
          return FunctorI::template fmap<crane::obj, Sum<Itree<E, T>, T>>(
              [=, k = k](const auto &x0) {
                return Sum<Itree<E, T>, T>::inl(k(x0));
              },
              h0(std::type_identity<crane::obj>{}, e));
        }
      },
      x);
}

template <MonadIter _tcI0, Monad _tcI1, Functor _tcI2, typename T1, typename T3,
          typename T4, typename F0>
Monads::stateT<T3, _tcI0::template M, T4> State::interp_state(F0 &&h0,
                                                              Itree<T1, T4> x) {
  return [=](const T3 &x0) {
    return crane_any_cast<typename _tcI0::template M<std::pair<T3, T4>>>(
        Interp::interp<MonadIter_stateT0<_tcI1, _tcI0, T3>,
                       Monads::Monad_stateT<_tcI1, T3>,
                       Monads::Functor_stateT<_tcI2, T3>, T1, T4>(h0, x)(x0));
  };
}
