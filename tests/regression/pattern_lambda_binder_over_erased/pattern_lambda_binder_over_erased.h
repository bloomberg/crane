#pragma once
/// @file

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
template <typename T> struct Exp0;
struct TFunctor_list;
struct TFunctor_exp;
template <typename T> struct Phi;

struct PatternLambdaBinderOverErased {
  static Nat bump(const Nat &n);
  static Phi<Nat> on_phi(const Phi<Nat> &p);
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
  typename I::template T<crane::obj>;
  {
    I::template tfmap<crane::obj, crane::obj>(
        std::declval<crane::fn<crane::obj(crane::obj)>>(),
        std::declval<typename I::template T<crane::obj>>())
  } -> std::convertible_to<typename I::template T<crane::obj>>;
};

/// @tparam _tcI0 instance of class TFunctor
template <TFunctor _tcI0, typename T2, typename T3, typename F0>
typename _tcI0::template T<T3> tfmap(F0 &&x,
                                     typename _tcI0::template T<T2> x0) {
  return _tcI0::template tfmap<T2, T3>(x, std::move(x0));
}

template <typename T> struct Exp0 {
  // TYPES
  struct Var {
    T t;
  };

  struct Lit {
    Nat n;
  };

  using variant_t = std::variant<Var, Lit>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Exp0() {}

  explicit Exp0(Var _v) : v_(std::move(_v)) {}

  explicit Exp0(Lit _v) : v_(std::move(_v)) {}

  template <typename CraneU>
  Exp0(const Exp0<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Exp0<CraneU>::Var>(_other.v())) {
            const auto &[t] = std::get<typename Exp0<CraneU>::Var>(_other.v());
            return Var{[&]() -> T {
              if constexpr (crane_convertible<T, const CraneU &>) {
                return crane_convert<T>(t);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[n] = std::get<typename Exp0<CraneU>::Lit>(_other.v());
            return Lit{n};
          }
        }()) {}

  static Exp0<T> var(T t) { return Exp0<T>(Var{std::move(t)}); }

  static Exp0<T> lit(Nat n) { return Exp0<T>(Lit{std::move(n)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct TFunctor_list {
  template <typename CraneA0> using T = List<CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static List<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> a0, List<CraneA0> a1) {
    return a1.template map<CraneA1>(std::move(a0));
  }
};

static_assert(TFunctor<TFunctor_list>);

struct TFunctor_exp {
  template <typename CraneA0> using T = Exp0<CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static Exp0<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f, Exp0<CraneA0> e) {
    if (std::holds_alternative<typename Exp0<CraneA0>::Var>(e.v_mut())) {
      auto &[t0] = std::get<typename Exp0<CraneA0>::Var>(e.v_mut());
      return Exp0<CraneA1>::var(f(std::move(t0)));
    } else {
      auto &[n0] = std::get<typename Exp0<CraneA0>::Lit>(e.v_mut());
      return Exp0<CraneA1>::lit(std::move(n0));
    }
  }
};

static_assert(TFunctor<TFunctor_exp>);

template <typename T> struct Phi {
  // DATA
  List<std::pair<Nat, Exp0<T>>> es;

  // ACCESSORS
  Phi<T> clone() const { return {es}; }

  template <typename CraneU> operator Phi<CraneU>() const {
    return {crane_convert<List<std::pair<Nat, Exp0<CraneU>>>>(es)};
  }

  // CREATORS
  static Phi<T> phi0(List<std::pair<Nat, Exp0<T>>> es) {
    return {std::move(es)};
  }
};

template <TFunctor _tcI0> struct TFunctor_phi {
  template <typename CraneA0> using T = Phi<CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static Phi<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f, Phi<CraneA0> p) {
    auto &[es0] = p;
    return Phi<CraneA1>::phi0(TFunctor_list::template tfmap<
        std::pair<Nat, Exp0<CraneA0>>, std::pair<Nat, Exp0<CraneA1>>>(
        [=, f = std::move(f)](std::pair<Nat, Exp0<CraneA0>> ie) {
          auto [i, e] = std::move(ie);
          return std::make_pair(
              std::move(i),
              _tcI0::template tfmap<CraneA0, CraneA1>(f, std::move(e)));
        },
        std::move(es0)));
  }
};
