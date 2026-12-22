#pragma once
/// @file
/// Tests effect operations used across module boundaries. Verifies that type
/// class instance resolution and effect erasure work correctly when effects are
/// defined in inner modules.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <fstream>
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

struct EffectCrossModule {
  /// Inner module defines a helper that returns a value.
  struct Inner {
    static void greet(const std::string &name);
    static std::string ask_name();

    /// Function taking a callback.
    template <typename A, typename F>
      requires std::is_invocable_r_v<A, F &, std::string &&>
    static A with_greeting(F &&f) {
      std::string name = ask_name();
      greet(name);
      return f(std::move(name));
    }
  };

  /// Outer code uses Inner's definitions.
  static void test_greet();
  static std::string test_ask_name();
  static int64_t test_with_greeting();
  /// Use Inner's helper in a recursive function.
  static void greet_all(const List<std::string> &names);
  /// Use two effects from different modules.
  static std::string combined_io_op();
};
