#pragma once
/// @file
/// A call at a function type whose result is applied to fewer arguments than
/// the closure it answers takes at once: the closure over the rest is grouped
/// as the position takes it, and the call evaluated once. Next to
/// `function_instance_hd_result_applied`. Expected: compiles; `t1 = 194`,
/// `t2 = 58`, `t3 = 49045`, `t4 = 36`.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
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

struct FunctionInstanceResultAppliedPartly {
  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, const A &>
  static A ap(const A &a, F &&f) {
    return f(a);
  }

  template <typename A> static A h(const List<A> &l, A d) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return d;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  }

  template <typename A> static A from_opt(const std::optional<A> &o, A d) {
    if (o.has_value()) {
      const A &x = *o;
      return x;
    }
    return d;
  }

  /// One argument of the three the closure takes.
  static uint64_t one(uint64_t b, uint64_t f);
  /// The argument another such call.
  static uint64_t nested(uint64_t b, uint64_t f);
  /// Bound, and applied twice after.
  static uint64_t bound(uint64_t b);
  /// Elements under an option, two in a list.
  static uint64_t elements(uint64_t b, uint64_t f);
  static inline const uint64_t t1 = one(7, 5);
  static inline const uint64_t t2 = nested(7, 5);
  static inline const uint64_t t3 = bound(7);
  static inline const uint64_t t4 = elements(7, 5);
};
