#pragma once
/// @file
/// Crane bug: `PrimArray.set` read its array, so a named array -- a parameter,
/// a let-bound value, a fold's accumulator -- always reached the overload of
/// `persistent_array::set` that copies. A loop setting an array it does not
/// keep copied the whole array at every step: filling a million entries copied
/// eight megabytes a million times. `set` now takes its array, which is passed
/// as an rvalue at its last use and updated in place when nothing else holds
/// it; one still used afterwards is copied, so every earlier version still
/// reads as it did.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <persistent_array.h>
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }
};

struct PersistentArraySetInPlace {
  /// Set @p count entries from @p i on, each to the low digit of how many are
  /// left to set, itself included.
  static persistent_array<uint64_t> fill_row(uint64_t count, int64_t i,
                                             persistent_array<uint64_t> a);
  /// @p rows rows of @p width entries: a million sets, nested so that neither
  /// recursion is deep.
  static persistent_array<uint64_t>
  fill(uint64_t rows, uint64_t width, int64_t row,
       persistent_array<uint64_t> a);
  static inline const persistent_array<uint64_t> big =
      fill(1000, 1000, INT64_C(0),
           persistent_array<uint64_t>(INT64_C(1000000), UINT64_C(7)));
  /// The same through `fold_left`, whose accumulator is a function's parameter.
  static persistent_array<uint64_t> by_fold(const List<int64_t> &l,
                                            persistent_array<uint64_t> a);
  /// An array still read after `set`: the set copies, and the old array keeps
  /// its value.
  static inline const std::pair<uint64_t, uint64_t> kept = []() {
    persistent_array<uint64_t> a =
        persistent_array<uint64_t>(INT64_C(4), UINT64_C(0));
    persistent_array<uint64_t> b = a.set(INT64_C(2), UINT64_C(5));
    return std::make_pair(a.get(INT64_C(2)), b.get(INT64_C(2)));
  }();
  /// Two arrays set from one: each sees only its own change.
  static inline const std::pair<std::pair<uint64_t, uint64_t>,
                                uint64_t> branches = []() {
    persistent_array<uint64_t> a =
        persistent_array<uint64_t>(INT64_C(4), UINT64_C(0));
    persistent_array<uint64_t> b = a.set(INT64_C(1), UINT64_C(1));
    persistent_array<uint64_t> c = a.set(INT64_C(1), UINT64_C(2));
    return std::make_pair(std::make_pair(a.get(INT64_C(1)), b.get(INT64_C(1))),
                          c.get(INT64_C(1)));
  }();
};
