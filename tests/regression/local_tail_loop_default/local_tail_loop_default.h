#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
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

struct LocalTailLoopDefault {
  /// A tail-recursive local fixpoint becomes a loop without `Crane Loopify`:
  /// its call depth is bounded however long the input, and it is an ordinary
  /// lambda rather than a self-applying one.
  static uint64_t sum_to(uint64_t n);

  /// The accumulator is an owned loop variable, rebuilt on every step.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, const uint64_t &>
  static List<uint64_t> rev_map(F0 &&f, const List<uint64_t> &l) {
    List<uint64_t> acc = List<uint64_t>::nil();
    // Tail recursion as a loop.
    List<uint64_t> cur_acc = std::move(acc);
    const List<uint64_t> *cur_l0 = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l0->v())) {
        return cur_acc;
      } else {
        const auto &[x, r] = std::get<List<uint64_t>::Cons>(cur_l0->v());
        cur_acc = List<uint64_t>::cons(f(x), std::move(cur_acc));
        cur_l0 = r.get();
      }
    }
  }
};
