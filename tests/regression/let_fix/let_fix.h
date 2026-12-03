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

struct LetFix {
  static uint64_t local_sum(const List<uint64_t> &l);

  template <typename A> static List<A> local_rev(const List<A> &l) {
    List<A> acc = List<A>::nil();
    const List<A> *cur_xs = &l;
    List<A> cur_acc = std::move(acc);
    while (const auto *c = std::get_if<typename List<A>::Cons>(&cur_xs->v())) {
      const auto &[x, rest] = *c;
      cur_xs = rest.get();
      cur_acc = List<A>::cons(x, std::move(cur_acc));
    }
    return cur_acc;
  }

  static List<uint64_t> local_flatten(const List<List<uint64_t>> &xss);
  static bool local_mem(uint64_t n, const List<uint64_t> &l);

  template <typename A> static uint64_t local_length(const List<A> &xs) {
    if (std::holds_alternative<typename List<A>::Nil>(xs.v())) {
      return 0;
    }
    const auto &[_, rest] = std::get<typename List<A>::Cons>(xs.v());
    return local_length<A>(*rest) + 1;
  }

  static inline const uint64_t test_sum =
      local_sum(List<uint64_t>::of({1, 2, 3, 4, 5}));
  static inline const List<uint64_t> test_rev =
      local_rev<uint64_t>(List<uint64_t>::of({1, 2, 3}));
  static inline const List<uint64_t> test_flatten =
      local_flatten(List<List<uint64_t>>::of(
          {List<uint64_t>::cons(1,
                                List<uint64_t>::cons(2, List<uint64_t>::nil())),
           List<uint64_t>::cons(3, List<uint64_t>::nil()),
           List<uint64_t>::of({4, 5, 6})}));
  static inline const bool test_mem_found =
      local_mem(3, List<uint64_t>::of({1, 2, 3, 4}));
  static inline const bool test_mem_missing =
      local_mem(9, List<uint64_t>::of({1, 2, 3, 4}));
  static constexpr uint64_t test_length = 4;
};
