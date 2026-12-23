#pragma once
/// @file
/// Tests higher-order functions with effectful callbacks and effect operations
/// used in complex type-level interactions.

#include "crane_fn.h"
#include <atomic>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <optional>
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

struct EffectHigherOrder {
  /// 1. Higher-order function with effectful callback
  template <typename F>
    requires std::is_invocable_r_v<void, F &, const std::string &>
  static void apply_effect(F &&f, const std::string &x) {
    f(x);
  }

  /// 2. Map-like function over a list with effects
  template <typename F>
    requires std::is_invocable_r_v<std::monostate, F &, const std::string &>
  static void for_each_str(F &&f, const List<std::string> &xs) {
    if (std::holds_alternative<List<std::string>::Nil>(xs.v())) {
      return;
    }
    const auto &[x, rest] = std::get<List<std::string>::Cons>(xs.v());
    f(x);
    for_each_str(f, *rest);
  }

  /// 3. Callback that returns a value
  template <typename F>
    requires std::is_invocable_r_v<std::string, F &, std::string &&>
  static std::string with_line(F &&f) {
    std::string _bind_result;
    std::getline(std::cin, _bind_result);
    return f(std::move(_bind_result));
  }

  /// 4. Nested bind in callback
  template <typename F>
    requires std::is_invocable_r_v<std::string, F &, std::string &&>
  static std::string transform_input(F &&f) {
    std::string line;
    std::getline(std::cin, line);
    return f(std::move(line));
  }

  /// 5. Effectful callback passed as argument
  static void greet_all(const List<std::string> &names);
  /// 6. Callback with env effect
  static std::string lookup_or_ask(const std::string &name);
  /// 7. Chain of lookups
  static List<std::string> lookup_all(const List<std::string> &names);
  /// 8. Effect in let-bound function
  static std::string process_input();
};
