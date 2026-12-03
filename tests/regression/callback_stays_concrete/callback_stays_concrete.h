#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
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
};

struct CallbackStaysConcrete {
  /// A callback the body only calls -- through a local fixpoint entered where
  /// it is written, or under a bind that is desugared into statements -- keeps
  /// its own type, and is passed by reference rather than erased into a
  /// `crane::fn`.
  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, const uint64_t &>
  static uint64_t sum_map_acc(F &&f, const List<uint64_t> &l, uint64_t acc) {
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return acc;
    }
    const auto &[x, r] = std::get<List<uint64_t>::Cons>(l.v());
    return sum_map_acc(f, *r, acc + f(x));
  }

  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, const uint64_t &>
  static uint64_t better_sum(F &&f, const List<uint64_t> &l) {
    uint64_t acc = 0;
    uint64_t cur_acc = acc;
    const List<uint64_t> *cur_l0 = &l;
    while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l0->v())) {
      const auto &[x, r] = *c;
      cur_acc = cur_acc + f(x);
      cur_l0 = r.get();
    }
    return cur_acc;
  }

  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, uint64_t &>
  static uint64_t apply_io(F &&f, uint64_t n) {
    return f(n);
  }
};
