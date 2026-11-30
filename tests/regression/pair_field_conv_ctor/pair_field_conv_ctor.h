#pragma once
/// @file
/// A converting constructor rebuilds a `std::pair` field as one value.
///
/// Crane gives every parametric inductive a converting constructor from
/// another instantiation of itself, and it rebuilds each field of each
/// constructor.  For a field whose type is another Crane inductive that works,
/// because the field type has a converting constructor of its own that
/// recurses `crane_any_cast` element by element.  For a field whose type is a
/// `std::pair` it does not: the emitted
///
/// this-\>v_ = ANN_prefix{texp\<T\>(a0)};
///
/// is a functional cast between two `std::pair`s, which resolves against
/// `std::pair`'s own converting constructor and so asks for
/// `is_constructible_v<Dt, const std::any &>`.  A Crane variant has no
/// `std::any` constructor, so there is no candidate:
///
/// error: no matching conversion for functional-style cast from
/// 'const texp\<std::any\>' to 'texp\<Dt\>'
///
/// The two field kinds sit on adjacent lines of the same constructor, one
/// compiling and one not, so the test carries its own control.  The recursion
/// has to stop treating a pair as one value and rebuild it componentwise.
///
/// Nothing in Rocq instantiates the constructor at `_U = std::any`: a tfmap
/// at two concrete types gets specialised instead.  Vellvm reaches it through
/// an erased higher-kinded chain; here the driver forces it directly, which
/// also settles the stronger claim that the constructor body is ill-formed on
/// its own terms however it is reached.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct Nat;
template <typename A> struct List;
struct Dt;
template <typename T> struct Exp0;
struct TFunctor_exp;
template <typename T> struct Ann;
struct TFunctor_ann;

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
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const A &>
  List<T1> map(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0, a1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a0), nullptr);
        List<T1> &_node =
            (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
        _loop_self = crane_raw(a1);
        continue;
      }
    }
    return std::move(*_root);
  }
};

template <typename I>
concept TFunctor = requires {
  typename I::template F<crane::obj>;
  {
    I::template tfmap<crane::obj, crane::obj>(
        std::declval<crane::fn<crane::obj(crane::obj)>>(),
        std::declval<typename I::template F<crane::obj>>())
  } -> std::convertible_to<typename I::template F<crane::obj>>;
};

/// @tparam _tcI0 instance of class TFunctor
template <TFunctor _tcI0, typename T2, typename T3, typename F0>
typename _tcI0::template F<T3> tfmap(F0 &&x,
                                     typename _tcI0::template F<T2> x0) {
  return _tcI0::template tfmap<T2, T3>(x, std::move(x0));
}

struct Dt {
  // TYPES
  struct DI {
    Nat a0;
  };

  struct DP {};

  using variant_t = std::variant<DI, DP>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Dt() {}

  explicit Dt(DI _v) : v_(std::move(_v)) {}

  explicit Dt(DP _v) : v_(_v) {}

  static Dt di(Nat a0) { return Dt(DI{std::move(a0)}); }

  static Dt dp() { return Dt(DP{}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

template <typename T> struct Exp0 {
  // TYPES
  struct EV {
    T a0;
  };

  struct EN {};

  using variant_t = std::variant<EV, EN>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Exp0() {}

  explicit Exp0(EV _v) : v_(std::move(_v)) {}

  explicit Exp0(EN _v) : v_(_v) {}

  template <typename CraneU>
  Exp0(const Exp0<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Exp0<CraneU>::EV>(_other.v())) {
            const auto &[a0] = std::get<typename Exp0<CraneU>::EV>(_other.v());
            return EV{[&]() -> T {
              if constexpr (crane_convertible<T, const CraneU &>) {
                return crane_convert<T>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            return EN{};
          }
        }()) {}

  static Exp0<T> ev(T a0) { return Exp0<T>(EV{std::move(a0)}); }

  static Exp0<T> en() { return Exp0<T>(EN{}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct TFunctor_exp {
  template <typename CraneA0> using F = Exp0<CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static Exp0<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f, Exp0<CraneA0> e) {
    if (std::holds_alternative<typename Exp0<CraneA0>::EV>(e.v_mut())) {
      auto &[a0] = std::get<typename Exp0<CraneA0>::EV>(e.v_mut());
      return Exp0<CraneA1>::ev(f(std::move(a0)));
    } else {
      return Exp0<CraneA1>::en();
    }
  }
};

static_assert(TFunctor<TFunctor_exp>);
template <typename t> using texp = std::pair<t, Exp0<t>>;

/// The two field kinds, side by side: a Crane container that converts, and a
/// `std::pair` that does not.
template <typename T> struct Ann {
  // TYPES
  struct ANN_metadata {
    List<T> a0;
  };

  struct ANN_prefix {
    texp<T> a0;
  };

  using variant_t = std::variant<ANN_metadata, ANN_prefix>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Ann() {}

  explicit Ann(ANN_metadata _v) : v_(std::move(_v)) {}

  explicit Ann(ANN_prefix _v) : v_(std::move(_v)) {}

  template <typename CraneU>
  Ann(const Ann<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Ann<CraneU>::ANN_metadata>(
                  _other.v())) {
            const auto &[a0] =
                std::get<typename Ann<CraneU>::ANN_metadata>(_other.v());
            return ANN_metadata{crane_convert<List<T>>(a0)};
          } else {
            const auto &[a0] =
                std::get<typename Ann<CraneU>::ANN_prefix>(_other.v());
            return ANN_prefix{crane_convert<texp<T>>(a0)};
          }
        }()) {}

  static Ann<T> ann_metadata(List<T> a0) {
    return Ann<T>(ANN_metadata{std::move(a0)});
  }

  static Ann<T> ann_prefix(texp<T> a0) {
    return Ann<T>(ANN_prefix{std::move(a0)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct TFunctor_ann {
  template <typename CraneA0> using F = Ann<CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static Ann<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f, Ann<CraneA0> a) {
    if (std::holds_alternative<typename Ann<CraneA0>::ANN_metadata>(a.v_mut())) {
      auto &[a0] = std::get<typename Ann<CraneA0>::ANN_metadata>(a.v_mut());
      return Ann<CraneA1>::ann_metadata(a0.template map<CraneA1>(std::move(f)));
    } else {
      auto &[a0] = std::get<typename Ann<CraneA0>::ANN_prefix>(a.v_mut());
      auto [t, e] = std::move(a0);
      return Ann<CraneA1>::ann_prefix(std::make_pair(
          f(std::move(t)),
          TFunctor_exp::template tfmap<CraneA0, CraneA1>(f, std::move(e))));
    }
  }
};

static_assert(TFunctor<TFunctor_ann>);
Ann<Dt> run(const Ann<Nat> &a);
