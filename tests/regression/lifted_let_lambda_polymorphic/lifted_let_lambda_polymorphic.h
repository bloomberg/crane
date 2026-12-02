#pragma once
/// @file
/// Crane bug: a local function bound by `let` in a polymorphic definition, and
/// applied there to fewer arguments than it takes, is lifted to a helper whose
/// template parameters the call cannot deduce. `compose` in `all` becomes
/// `template <T1, T2, T3, F0, F1> T2 all_crane_compose(F0&&, F1&&, const T3)`:
/// `T1` occurs only in a `requires` clause, and the partial application
/// `compose op op` passes no explicit type arguments, so "no matching function
/// for call to 'all_crane_compose'". The monomorphic version compiles. A
/// section `Let` is the same lift, so `quad` and `all` in section `S` fail the
/// same way.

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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }
};

struct LiftedLetLambdaPolymorphic {
  template <typename A, typename F0> static List<crane::fn<A(A)>> all(F0 &&op) {
    crane::fn<A(crane::fn<A(A)>, crane::fn<A(A)>, A)> compose =
        [](const crane::fn<A(A)> &f, const crane::fn<A(A)> &g, const A &x) {
          return f(g(x));
        };
    return List<crane::fn<A(A)>>::cons(
        [=, compose = std::move(compose)](A _pa0) {
          return compose(op, op, _pa0);
        },
        List<crane::fn<A(A)>>::cons(op, List<crane::fn<A(A)>>::nil()));
  }

  static inline const uint64_t from_let =
      all<uint64_t>([](uint64_t _x0) -> uint64_t {
        return 2 * _x0;
      })
          .template fold_left<uint64_t>(
          [](uint64_t a, const crane::fn<uint64_t(uint64_t)> &f) {
            return f(a);
          },
          UINT64_C(1));

  template <typename B>
  static B quad(std::type_identity_t<crane::fn<B(B, B)>> op, const B &x) {
    crane::fn<B(B)> twice =
        [=, op = std::move(op)](const B &x0) { return op(x0, x0); };
    return twice(twice(x));
  }

  static inline const uint64_t from_section = quad<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      UINT64_C(1));
};
