#pragma once
/// @file
/// Test: recursive monadic functions building data structures from effects.
/// Exercises: fixpoint + bind interaction, block template in recursive context,
/// constructor calls after effects, higher-order effect callbacks.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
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

struct EffectRecursiveList {
  /// 1. Recursive function building a list from stdin lines
  static List<std::string> read_n_lines(uint64_t n);

  /// 2. Map a function over a list with effects
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<void, F0 &, const std::string &>
  static void map_effect(F0 &&f, const List<std::string> &xs) {
    if (std::holds_alternative<List<std::string>::Nil>(xs.v())) {
      return;
    } else {
      const auto &[x, xs_] = std::get<List<std::string>::Cons>(xs.v());
      f(x);
      map_effect(f, *xs_);
    }
  }

  /// 3. Fold a list with effects, accumulating a result
  static std::string fold_effect(const List<std::string> &xs,
                                 const std::string &acc);
  /// 4. Read lines and store each in env with index
  static uint64_t store_lines(const std::string &prefix, uint64_t n);
  /// 5. Collect env values into a list
  static List<std::optional<std::string>>
  collect_envs(const List<std::string> &names);
  /// 6. Read a line and prepend to existing list
  static List<std::string> read_and_prepend(const List<std::string> &xs);
};
