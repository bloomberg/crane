#pragma once
/// @file
/// Crane bug: a `Prop`-sorted binder ahead of a `Type` binder shifts which of a
/// function's parameters Crane thinks are erased, so the call boxes the
/// arguments of the type the `Type` binder stands for.
/// - `pick {P : Prop} {A : Type} (d : A) (l : list A)` is called
/// `pick<uint64_t>(crane::obj(0), ...)` against `T1 pick(T1 d, ...)`: "no
/// matching function for call to 'pick'".
/// - `pick2 {P : Prop} {A : Type} (H : P) (d e : A)`, called as `pick2 t 4 5`,
/// becomes `pick2<uint64_t>(crane::obj(5), crane::obj(4))`: boxed, and in the
/// wrong order.
/// - An inductive `guarded (P : Prop) (A : Type)` used through `gget {P A}`
/// fails the same way.
/// - So does a section's `Variable P : nat -> Prop` declared before its
/// `Variable A : Type`. `{A : Type} {P : Prop}`, in that order, works.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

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

struct PropBinderBeforeTypeBinder {
  template <typename A> static A pick(A d, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return d;
    } else {
      const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
      return x;
    }
  }

  static inline const uint64_t picked = pick<uint64_t>(
      UINT64_C(0), List<uint64_t>::cons(UINT64_C(5), List<uint64_t>::nil()));

  template <typename A> static A pick2(const A &, A e) { return e; }

  static inline const uint64_t second =
      pick2<uint64_t>(UINT64_C(4), UINT64_C(5));

  template <typename A> struct guarded {
    // TYPES
    struct G {
      A a0;
    };

    struct N {};

    using variant_t = std::variant<G, N>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    guarded() {}

    explicit guarded(G _v) : v_(std::move(_v)) {}

    explicit guarded(N _v) : v_(_v) {}

    static guarded<A> g(A a0) { return guarded<A>(G{std::move(a0)}); }

    static guarded<A> n() { return guarded<A>(N{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P0, typename F0>
    requires std::is_invocable_r_v<P0, F0 &, const A &>
  static P0 guarded_rect(F0 &&f, P0 f0, const guarded<A> &g) {
    if (std::holds_alternative<typename guarded<A>::G>(g.v())) {
      const auto &[a] = std::get<typename guarded<A>::G>(g.v());
      return f(a);
    } else {
      return f0;
    }
  }

  template <typename A, typename P0, typename F0>
  static P0 guarded_rec(F0 &&f, P0 f0, const guarded<A> &g) {
    return guarded_rect<A, P0>(f, std::move(f0), g);
  }

  template <typename A> static A gget(A d, const guarded<A> &g) {
    if (std::holds_alternative<typename guarded<A>::G>(g.v())) {
      const auto &[x] = std::get<typename guarded<A>::G>(g.v());
      return x;
    } else {
      return d;
    }
  }

  static inline const uint64_t guard_sum =
      gget<uint64_t>(UINT64_C(0), guarded<uint64_t>::g(UINT64_C(5))) +
      gget<uint64_t>(UINT64_C(7), guarded<uint64_t>::n());

  template <typename A, typename F0>
  static A sel(F0 &&dec, A def, uint64_t n, A a) {
    if (dec(n)) {
      return a;
    }
    return def;
  }

  static inline const uint64_t selected = sel<uint64_t>(
      [](uint64_t n) { return n == 2; },
      UINT64_C(0),
      2,
      UINT64_C(6));
};
