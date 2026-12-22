#pragma once
/// @file
/// A fixpoint returning closures picks one by an `if` whose condition is a
/// match on `t` again, with a nested match in the arm of `A`. Applying the
/// closures to the parameter eta-expansion adds copies a branch into several,
/// and each copy is given occurrences of its own. Expected: extracts under
/// `CRANE_CHECK_IR`; `t = 2`.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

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

struct FixClosureBranchOccurrenceAnomaly {
  struct e {
    // TYPES
    struct A {
      uint64_t a0;
    };

    struct B {
      std::shared_ptr<e> a0;
    };

    struct C {};

    using variant_t = std::variant<A, B, C>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e() {}

    explicit e(A _v) : v_(std::move(_v)) {}

    explicit e(B _v) : v_(std::move(_v)) {}

    explicit e(C _v) : v_(_v) {}

    static e a(uint64_t a0) { return e(A{a0}); }

    static e b(crane::shared_child_slot<e> a0) { return e(B{a0.take()}); }

    static e c() { return e(C{}); }

    // MANIPULATORS
    ~e() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<e> {
        if (auto *_alt = std::get_if<B>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<e> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    e(const e &) = default;
    e &operator=(const e &) = default;
    e(e &&) = default;
    e &operator=(e &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P e_rect(F &&a, G &&b, P c, const e &e0) {
    if (std::holds_alternative<e::A>(e0.v())) {
      const auto &[n] = std::get<e::A>(e0.v());
      return a(n);
    } else if (std::holds_alternative<e::B>(e0.v())) {
      const auto &[e1] = std::get<e::B>(e0.v());
      return b(*e1, e_rect<P>(a, b, std::move(c), *e1));
    } else {
      return c;
    }
  }

  template <typename P, typename F, typename G>
  static P e_rec(F &&a, G &&b, P c, const e &e0) {
    return e_rect<P>(a, b, std::move(c), e0);
  }

  static List<uint64_t> f(const e &t0, uint64_t z, uint64_t x);
  static inline const uint64_t t = []() {
    auto &&_sv = f(e::a(2), 1, 3);
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[x, _] = std::get<List<uint64_t>::Cons>(_sv.v());
      return x;
    }
  }();
};
