#pragma once
/// @file
/// Crane bug: `Monads.Thread` maps a `thread` to `std::thread`, whose rules a
/// Rocq program is not bound by.
/// - A thread spawned and never joined: destroying a joinable `std::thread`
/// calls `std::terminate`.
/// - A thread joined twice: the second `join` throws `std::system_error`
/// ("thread::join failed: Invalid argument").
/// - Threads kept in a `list` are `const` elements, and `std::thread::join` is
/// not `const`: "'this' argument to member function 'join' has type 'const
/// std::thread'". A handle shared by its copies, joining at most once (and on
/// its last release), has the semantics the Rocq type has.

#include "crane_fn.h"
#include "shared_block.h"
#include <atomic>
#include <cstdint>
#include <future>
#include <memory>
#include <utility>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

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

struct ThreadHandleSemantics {
  static void work(uint64_t _x);
  static uint64_t never_joined(uint64_t n);
  static uint64_t joined_twice(uint64_t n);
  static List<std::shared_future<void>> spawn_all(const List<uint64_t> &l);
  static void join_all(const List<std::shared_future<void>> &l);
  static inline const uint64_t r1 = never_joined(3);
  static inline const uint64_t r2 = joined_twice(4);
  static inline const uint64_t r3 = []() {
    List<std::shared_future<void>> hs = spawn_all(List<uint64_t>::cons(
        UINT64_C(1), List<uint64_t>::cons(
                         UINT64_C(2), List<uint64_t>::cons(
                                          UINT64_C(3),
                                          List<uint64_t>::nil()))));
    join_all(hs);
    return UINT64_C(7);
  }();
};
