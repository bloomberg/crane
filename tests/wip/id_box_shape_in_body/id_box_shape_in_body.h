#pragma once
/// @file
/// Crane bug, found by Ephyra round 31: a lambda handed to `id` (declared at
/// `crane::obj`) whose body calls `fold_right`. The lambda is built in a box,
/// and the box's canonical erased shape leaks into the body: the receiver and
/// the initial value are `List<crane::obj>::nil()` while the folded function
/// takes `List<uint64_t>`, "no matching member function for call to
/// 'fold_right'". Only the lambda's result is in the box. Expected: `f = 1`.
/// Present at 081553f85.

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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f0, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f0(std::move(cur_a0), b);
    }
    return cur_a0;
  }
};

struct Datatypes {
  template <typename A> static A id(A x);
};

struct IdBoxShapeInBody {
  static inline const uint64_t f =
      Datatypes::id<crane::fn<List<uint64_t>(uint64_t)>>(
          [](uint64_t) { return List<uint64_t>::nil(); })(UINT64_C(0))
          .template fold_left<uint64_t>(
              [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
              UINT64_C(1));
};

template <typename A> A Datatypes::id(A x) { return x; }
