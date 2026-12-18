#pragma once
/// @file
/// A type projection of a class reached through a subclass field is reduced at
/// its first occurrence as at every later one.
///
/// Reduced from Vellvm's `Run.run_program`. `state` is a field of `MS`, a class
/// parameterised by `Params`; the instance found for it is the `mm` field of
/// `mpV`. Extraction reduces such a projection only once `state` is known to be
/// a class field, which it learns by extracting the class -- the one the
/// projection's own type takes as its record argument. That class was read off
/// the projection's first argument, here `Params`, so `MS` was not extracted
/// yet at `run_program`'s signature: `state` stayed abstract there and spelled
/// `crane::obj`, while `Res`, extracted after, reduced it to `State`. The match
/// on `r` then named its constructors at `Sum<Err, pair<pair<obj, ...>, ...>>`,
/// another instantiation than `r`'s, which libc++ rejects ("a parameter pack
/// may not be accessed at an out of bounds index"). The record is the last
/// argument of a projection, after the class's parameters.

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

/// Polymorphic lists and some operations.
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

  template <typename U>
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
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

  /// Functorial map (`fmap` in Haskell).
  template <typename E, typename R, typename S>
  static Itree<E, S> map(const std::type_identity_t<crane::fn<S(R)>> &f,
                         const Itree<E, R> &t) {
    return bind<E, R, S>(t, [=, f = f](const R &x) {
      return Itree<E, S>::go(ItreeF<E, S, Itree<E, S>>::retf(f(x)));
    });
  }
};

template <typename I>
concept Params = requires {
  typename I::ptr;
  { I::mkp(std::declval<Nat>()) } -> std::convertible_to<typename I::ptr>;
};
template <typename I>
concept MS = requires {
  typename I::state;
} && (requires {
  {
    I::init()
  }
  -> std::convertible_to<typename I::state>;
} || requires {
  {
    I::init
  }
  -> std::convertible_to<typename I::state>;
});
template <typename I>
concept MP = requires {
  typename I::mm;
  { I::foo() } -> std::convertible_to<Nat>;
};

struct SubclassTypeProjectionAlias {
  using ptr = crane::obj;
  enum class Err { E1, E2 };
  using state = crane::obj;

  template <typename ptr> struct State {
    List<ptr> mem;
  };

  template <Params ParamsI> struct msV {
    using ptr = typename ParamsI::ptr;
    using state = State<typename ParamsI::ptr>;

    static State<typename ParamsI::ptr> init() {
      return State<typename ParamsI::ptr>{List<typename ParamsI::ptr>::nil()};
    }
  };

  template <Params ParamsI> struct mpV {
    using mm = msV<ParamsI>;
    using ptr = typename ParamsI::ptr;
    using state = typename mm::state;

    static Nat foo() { return Nat::o(); }
  };

  template <typename ptr> struct dv {
    // TYPES
    struct DV0 {
      ptr a0;
    };

    struct DN {
      Nat a0;
    };

    using variant_t = std::variant<DV0, DN>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    dv() {}

    explicit dv(DV0 _v) : v_(std::move(_v)) {}

    explicit dv(DN _v) : v_(std::move(_v)) {}

    template <typename U>
      requires crane_convertible<ptr, const U &>
    dv(const dv<U> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename dv<U>::DV0>(_other.v())) {
              const auto &[a0] = std::get<typename dv<U>::DV0>(_other.v());
              return DV0{[&]() -> ptr {
                if constexpr (crane_convertible<ptr, const U &>) {
                  return crane_convert<ptr>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              const auto &[a0] = std::get<typename dv<U>::DN>(_other.v());
              return DN{a0};
            }
          }()) {}

    static dv<ptr> dv0(ptr a0) { return dv<ptr>(DV0{std::move(a0)}); }

    static dv<ptr> dn(Nat a0) { return dv<ptr>(DN{std::move(a0)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <Params ParamsI, typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const typename ParamsI::ptr &> &&
             std::is_invocable_r_v<P, G &, const Nat &>
  static P dv_rect(F &&dV, G &&dN, const dv<typename ParamsI::ptr> &d) {
    if (std::holds_alternative<typename dv<typename ParamsI::ptr>::DV0>(d.v())) {
      const auto &[p] =
          std::get<typename dv<typename ParamsI::ptr>::DV0>(d.v());
      return dV(p);
    } else {
      const auto &[n] = std::get<typename dv<typename ParamsI::ptr>::DN>(d.v());
      return dN(n);
    }
  }

  template <Params ParamsI, typename P, typename F, typename G>
  static P dv_rec(F &&dV, G &&dN, const dv<typename ParamsI::ptr> &d) {
    return dv_rect<ParamsI, P>(dV, dN, d);
  }

  template <typename ptr> using FusedS = std::pair<State<ptr>, List<Nat>>;
  template <typename ptr, typename X> using Res = std::pair<FusedS<ptr>, X>;

  template <Params ParamsI>
  static Itree<crane::obj,
               Res<typename ParamsI::ptr, dv<typename ParamsI::ptr>>> interp() {
    return Itree<crane::obj,
                 Res<typename ParamsI::ptr, dv<typename ParamsI::ptr>>>::go(
        ItreeF<
            crane::obj,
            std::pair<std::pair<State<typename ParamsI::ptr>, List<Nat>>,
                      dv<typename ParamsI::ptr>>,
            Itree<crane::obj,
                  std::pair<std::pair<State<typename ParamsI::ptr>, List<Nat>>,
                            dv<typename ParamsI::ptr>>>>::retf(std::make_pair(
            std::make_pair(mpV<ParamsI>::mm::init(), List<Nat>::nil()),
            dv<typename ParamsI::ptr>::dn(Nat::s(Nat::s(Nat::s(Nat::o())))))));
  }

  template <Params ParamsI>
  static Itree<crane::obj, Sum<Err, dv<typename ParamsI::ptr>>>
  run_program(const Itree<
      crane::obj,
      Sum<Err, std::pair<std::pair<State<typename ParamsI::ptr>, List<Nat>>,
                         dv<typename ParamsI::ptr>>>> &t) {
    return ITree::bind<crane::obj, Sum<Err, Res<typename ParamsI::ptr,
                                                dv<typename ParamsI::ptr>>>,
                       Sum<Err, dv<typename ParamsI::ptr>>>(
        t,
        [](const Sum<
            Err, std::pair<std::pair<State<typename ParamsI::ptr>, List<Nat>>,
                           dv<typename ParamsI::ptr>>> &r) {
          return Itree<crane::obj, Sum<Err, dv<typename ParamsI::ptr>>>::go(
              ItreeF<crane::obj, Sum<Err, dv<typename ParamsI::ptr>>,
                     Itree<crane::obj,
                           Sum<Err, dv<typename ParamsI::ptr>>>>::retf([&]() {
                if (std::holds_alternative<typename Sum<
                        Err, std::pair<std::pair<State<typename ParamsI::ptr>,
                                                 List<Nat>>,
                                       dv<typename ParamsI::ptr>>>::Inl>(r.v())) {
                  const auto &[e] =
                      std::get<typename Sum<
                          Err, std::pair<std::pair<State<typename ParamsI::ptr>,
                                                   List<Nat>>,
                                         dv<typename ParamsI::ptr>>>::Inl>(
                          r.v());
                  return Sum<Err, dv<typename ParamsI::ptr>>::inl(e);
                } else {
                  const auto &[r0] =
                      std::get<typename Sum<
                          Err, std::pair<std::pair<State<typename ParamsI::ptr>,
                                                   List<Nat>>,
                                         dv<typename ParamsI::ptr>>>::Inr>(
                          r.v());
                  const auto &[_, d] = r0;
                  return Sum<Err, dv<typename ParamsI::ptr>>::inr(d);
                }
              }()));
        });
  }

  struct natParams {
    using ptr = Nat;

    static Nat mkp(Nat n) { return n; }
  };

  static_assert(Params<natParams>);
  static Itree<crane::obj, Sum<Err, dv<natParams::ptr>>> run();
};
