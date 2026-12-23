#pragma once
/// @file
/// Edge cases for polymorphic functions over effects and itrees.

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

struct EffectPoly {
  /// 1. Polymorphic monadic map
  ///
  /// @tparam G callable for parameter @p m
  template <typename A, typename B, typename F, typename G>
    requires std::is_invocable_r_v<B, F &, A &&> &&
             std::is_invocable_r_v<A, G &>
  static B map_result(F &&f, G &&m) {
    return f(m());
  }

  static uint64_t test_map_result();

  /// 2. Polymorphic bind-and-return
  template <typename A> static A lift_pure(const A &x) { return x; }

  static uint64_t test_lift_nat();
  static std::string test_lift_string();
  static bool test_lift_bool();

  /// 3. Monadic when / guard
  template <typename F> static void when_(bool b, F &&action) {
    if (b) {
      action();
    }
  }

  static void test_when();

  /// 4. Monadic unless
  template <typename F> static void unless(bool b, F &&action) {
    if (b) {
      return;
    }
    action();
  }

  static void test_unless();
  /// 5. Monadic sequence of list of actions
  static void sequence_void(const List<crane::fn<std::monostate()>> &actions);
  static void test_sequence_void();

  /// 6. Polymorphic fold over itree results
  template <typename A, typename B, typename F>
    requires std::is_invocable_r_v<A, F &, const A &, const B &>
  static A fold_m(F &&f, const A &init, const List<B> &xs) {
    if (std::holds_alternative<typename List<B>::Nil>(xs.v())) {
      return init;
    }
    const auto &[x, rest] = std::get<typename List<B>::Cons>(xs.v());
    return fold_m<A, B>(f, f(init, x), *rest);
  }

  static uint64_t sum_with_logging(uint64_t acc, uint64_t n);
  static uint64_t test_fold();
  /// 7. Returning a pair from a monadic computation
  static std::pair<std::string, std::string> read_two_lines();
  /// 8. Chaining monadic functions with different return types
  static int64_t chain_types();
};
