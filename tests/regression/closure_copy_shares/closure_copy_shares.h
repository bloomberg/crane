#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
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

/// A closure is a shared, immutable value: copying one copies a pointer. The
/// closures below capture a list and other closures, so a copy that cloned its
/// captures would allocate.
struct ClosureCopyShares {
  static uint64_t sum(const List<uint64_t> &l);
  /// Captures a list.
  static uint64_t adder(const List<uint64_t> &l, uint64_t x);

  /// Captures two closures.
  template <typename F, typename G>
    requires std::is_invocable_r_v<uint64_t, F &, uint64_t> &&
             std::is_invocable_r_v<uint64_t, G &, uint64_t &>
  static uint64_t compose(F &&f, G &&g, uint64_t x) {
    return f(g(x));
  }

  /// Stored in a list, so they are function values rather than functions.
  static inline const List<crane::fn<uint64_t(uint64_t)>> closures = []() {
    return []() {
      crane::fn<uint64_t(uint64_t)> a = []() {
        auto _pa0 = List<uint64_t>::of({1, 2, 3, 4, 5, 6, 7, 8});
        return [=](uint64_t _x0) -> uint64_t { return adder(_pa0, _x0); };
      }();
      return List<crane::fn<uint64_t(uint64_t)>>::cons(
          a,
          List<crane::fn<uint64_t(uint64_t)>>::cons(
              [=](uint64_t _x0) -> uint64_t {
                return compose(
                    a,
                    [=, a = a](uint64_t _x0) -> uint64_t {
                      return compose([](uint64_t x) { return x + 1; }, a, _x0);
                    },
                    _x0);
              },
              List<crane::fn<uint64_t(uint64_t)>>::nil()));
    }();
  }();
};
