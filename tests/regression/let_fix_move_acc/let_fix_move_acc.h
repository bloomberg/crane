#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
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

struct LetFixMoveAcc {
  template <typename A> static List<A> reverse_list(const List<A> &l) {
    List<A> acc = List<A>::nil();
    // Tail recursion as a loop.
    List<A> cur_acc = std::move(acc);
    const List<A> *cur_xs = &l;
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_xs->v())) {
        return cur_acc;
      } else {
        const auto &[x, rest] = std::get<typename List<A>::Cons>(cur_xs->v());
        cur_acc = List<A>::cons(x, std::move(cur_acc));
        cur_xs = rest.get();
      }
    }
  }

  template <typename A> static List<A> snoc(const List<A> &l, const A &x) {
    auto rev = [](const List<A> &xs, List<A> acc) -> List<A> {
      // Tail recursion as a loop.
      List<A> cur_acc = std::move(acc);
      const List<A> *cur_xs = &xs;
      while (true) {
        if (std::holds_alternative<typename List<A>::Nil>(cur_xs->v())) {
          return cur_acc;
        } else {
          const auto &[y, rest] = std::get<typename List<A>::Cons>(cur_xs->v());
          cur_acc = List<A>::cons(y, std::move(cur_acc));
          cur_xs = rest.get();
        }
      }
    };
    return rev(rev(l, List<A>::nil()), List<A>::cons(x, List<A>::nil()));
  }

  static inline const List<uint64_t> test_rev =
      reverse_list<uint64_t>(List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(
              UINT64_C(2),
              List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil()))));
  static inline const List<uint64_t> test_snoc = snoc<uint64_t>(
      List<uint64_t>::cons(
          UINT64_C(10),
          List<uint64_t>::cons(UINT64_C(20), List<uint64_t>::nil())),
      UINT64_C(30));
};
