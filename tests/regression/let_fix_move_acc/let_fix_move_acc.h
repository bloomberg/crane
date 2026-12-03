#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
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

struct LetFixMoveAcc {
  template <typename A> static List<A> reverse_list(const List<A> &l) {
    List<A> cur_acc = List<A>::nil();
    const List<A> *cur_xs = &l;
    while (const auto *c = std::get_if<typename List<A>::Cons>(&cur_xs->v())) {
      const auto &[x, rest] = *c;
      cur_acc = List<A>::cons(x, std::move(cur_acc));
      cur_xs = rest.get();
    }
    return cur_acc;
  }

  template <typename A> static List<A> snoc(const List<A> &l, const A &x) {
    auto rev = [&](const List<A> &xs, List<A> acc) -> List<A> {
      List<A> cur_acc = std::move(acc);
      const List<A> *cur_xs = &xs;
      while (const auto *c =
                 std::get_if<typename List<A>::Cons>(&cur_xs->v())) {
        const auto &[y, rest] = *c;
        cur_acc = List<A>::cons(y, std::move(cur_acc));
        cur_xs = rest.get();
      }
      return cur_acc;
    };
    return rev(rev(l, List<A>::nil()), List<A>::cons(x, List<A>::nil()));
  }

  static inline const List<uint64_t> test_rev =
      reverse_list<uint64_t>(List<uint64_t>::of({1, 2, 3}));
  static inline const List<uint64_t> test_snoc = snoc<uint64_t>(
      List<uint64_t>::cons(10, List<uint64_t>::cons(20, List<uint64_t>::nil())),
      30);
};
