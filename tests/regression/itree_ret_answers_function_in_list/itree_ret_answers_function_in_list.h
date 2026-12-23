#pragma once
/// @file
/// A list of functions `A -> itree ioE A` is passed to a polymorphic function
/// at `A := nat -> nat`, each element answering a function through the ITree
/// library's `Ret`. The tree's event family is opaque to C++, which says
/// nothing about how the answer is held, so the element returns the closure as
/// itself, not boxed. `t` prints "a" and answers 4.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <iostream>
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }
};

struct ItreeRetAnswersFunctionInList {
  template <typename A>
  static A chain(const List<crane::fn<A(A)>> &l, const A &x) {
    return l.template fold_left<crane::fn<A(std::monostate)>>(
        [](crane::fn<A(std::monostate)> m, crane::fn<A(A)> f) {
          return [=, f = std::move(f), m = std::move(m)](std::monostate) {
            return f(m(std::monostate{}));
          };
        },
        [=, x = x](std::monostate) { return x; })(std::monostate{});
  }

  static uint64_t t();
};
