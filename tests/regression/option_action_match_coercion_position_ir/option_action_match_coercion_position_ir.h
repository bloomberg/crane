#pragma once
/// @file
/// The action of a `bind` is a match whose branches are actions: one taken from
/// an option that is itself chosen by a match, the other `orelse` at
/// `get_line`. The action is generated under its own result type (`string`),
/// not the enclosing function's (`option string`), and the position plan plans
/// its coercions under the same type, so the `CRANE_CHECK_IR` check of coercion
/// positions agrees. Found by cranefuzz round 58 (FZ_EFFX, FZ_SEP). Expected:
/// extracts; `t` prints nothing and answers 1.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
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

struct OptionActionMatchCoercionPositionIr {
  template <typename A, typename F, typename G>
    requires std::is_invocable_r_v<std::optional<A>, F &>
  static A orelse(F &&m, G &&k) {
    std::optional<A> o = m();
    if (o.has_value()) {
      const A &x = *o;
      return x;
    }
    return k();
  }

  static std::optional<std::string> f(const List<bool> &l);
  static uint64_t t();
};
