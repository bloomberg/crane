#pragma once
/// @file
/// Tests for closures and higher-order functions in monadic context. Targets
/// lambda capture, partial application, and HOF patterns.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <iostream>
#include <memory>
#include <ranges>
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

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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

struct MonadicClosure {
  /// 1. Lambda capturing a bind result
  static int64_t capture_bind();

  /// 2. Higher-order function taking a pure callback
  ///
  /// @tparam G callable for parameter @p m
  template <typename A, typename B, typename F, typename G>
    requires std::is_invocable_r_v<B, F &, A &&> &&
             std::is_invocable_r_v<A, G &>
  static B apply_after_effect(F &&f, G &&m) {
    return f(m());
  }

  static int64_t test_apply_after();
  /// 3. Function returning a closure from monadic context
  static crane::fn<std::string(std::string)> make_greeter();

  /// 4. Passing effectful result to a HOF
  template <typename F>
    requires std::is_invocable_r_v<int64_t, F &, int64_t>
  static int64_t with_length(F &&f) {
    std::string line;
    std::getline(std::cin, line);
    return f(static_cast<int64_t>(std::string_view{line}.size()));
  }

  static int64_t test_with_length();
  /// 5. Nested closures over bindings
  static int64_t nested_capture();

  /// 6. Closure used in a fold-like pattern
  template <typename F>
  static uint64_t count_matching(F &&pred, const List<std::string> &xs) {
    if (std::holds_alternative<List<std::string>::Nil>(xs.v())) {
      return 0;
    }
    const auto &[x, rest] = std::get<List<std::string>::Cons>(xs.v());
    uint64_t n = count_matching(pred, *rest);
    if (pred(x)) {
      return n + 1;
    }
    return n;
  }

  static uint64_t test_count();
  /// 7. Effect inside a let, result used later
  static int64_t let_effect_capture();
  /// 8. Two closures with different captured variables
  static std::pair<int64_t, int64_t> two_closures();
};
