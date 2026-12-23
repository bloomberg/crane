#pragma once
/// @file
/// A list holds a function to actions answering `unit` that has a name, by a
/// definition or by a `let`, and is passed to `each`. The definition answers
/// `void` and the elements `std::monostate`: an adapter stands between. Next to
/// `unit_action_variable_polymorphic_argument`, where an action and not a
/// function is held. Found by cranefuzz round 59 (FZ_EFFX). Expected: `t`
/// prints "zz" and answers 1, `t_let` prints "zz" and answers 1.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <iostream>
#include <memory>
#include <string>
#include <string_view>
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

struct PrintingFunctionInList {
  template <typename A, typename F>
    requires std::is_invocable_r_v<std::monostate, F &, const A &>
  static void each(F &&f, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return;
    }
    const auto &[x, r] = std::get<typename List<A>::Cons>(l.v());
    f(x);
    each<A>(f, *r);
  }

  static void w(const std::string &s);
  static uint64_t t();
  static uint64_t t_let();
};
