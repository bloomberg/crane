#pragma once
/// @file
/// Crane bug: `Mapping.Std.Par` maps a `future` to `std::future`, which can be
/// read once and only by its owner, while a Rocq future is an ordinary value.
/// - Reading a future twice, `get_thread t` then `get_thread t` again, calls
/// `get()` on a `std::future` the first call emptied: a member call on a null
/// shared state, undefined behaviour that UndefinedBehavior Sanitizer, which
/// this test is compiled with, reports.
/// - Futures kept in a `list` are `const` elements, and `std::future::get` is
/// not `const`: "'this' argument to member function 'get' has type 'const
/// std::future\<unsigned long long\>'". `std::shared_future` has the value
/// semantics the Rocq type has.

#include "crane_fn.h"
#include "shared_block.h"
#include <atomic>
#include <cstdint>
#include <future>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <utility>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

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

struct ParFutureReadTwice {
  static uint64_t sq(uint64_t n);
  static uint64_t twice(uint64_t n);
  static List<std::shared_future<uint64_t>> spawn_all(const List<uint64_t> &l);
  static uint64_t join_all(const List<std::shared_future<uint64_t>> &l);
  static inline const uint64_t listed = []() {
    List<std::shared_future<uint64_t>> _bind_result =
        spawn_all(List<uint64_t>::of({1, 2, 3}));
    return join_all(_bind_result);
  }();
};
