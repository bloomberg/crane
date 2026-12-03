#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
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

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

/// A lent parameter of a value inductive is passed by const reference whether
/// its type names the inductive or an abbreviation of it
/// (`Translation_support.names_value_inductive`); a frame machine holds one so
/// by pointer.
struct LentAliasByReference {
  using bag = List<uint64_t>;
  template <typename A> using table = List<std::pair<uint64_t, A>>;
  /// An abbreviation of an abbreviation.
  using big_bag = bag;
  /// Read only: lent, by const reference.
  static uint64_t bag_size(const bag &x);
  static uint64_t big_bag_size(const big_bag &x);
  /// Not tail recursive: a frame machine, whose frames point at the cells of
  /// the lent bag rather than copying them.
  static uint64_t bag_sum(const List<uint64_t> &b);

  template <typename A>
  static A lookup(uint64_t k, A d, const List<std::pair<uint64_t, A>> &t) {
    const List<std::pair<uint64_t, A>> *cur_t = &t;
    while (const auto *c =
               std::get_if<typename List<std::pair<uint64_t, A>>::Cons>(
                   &cur_t->v())) {
      const auto &[p, r] = *c;
      const auto &[k_, v] = p;
      if (k == k_) {
        return v;
      }
      cur_t = r.get();
    }
    return d;
  }

  /// Two lent abbreviation-typed parameters, walked in step.
  static uint64_t dot(const List<uint64_t> &a, const List<uint64_t> &b);
  /// Kept whole: owned, by value, moved in.
  static bag push(uint64_t x, const List<uint64_t> &b);
  static inline const bag sample = List<uint64_t>::of({1, 2, 3, 4});
  static inline const table<uint64_t> names =
      List<std::pair<uint64_t, uint64_t>>::of(
          {std::make_pair(UINT64_C(1), UINT64_C(10)),
           std::make_pair(UINT64_C(2), UINT64_C(20)),
           std::make_pair(UINT64_C(3), UINT64_C(30))});
  static inline const uint64_t test_size = bag_size(sample);
  static inline const uint64_t test_big_size = big_bag_size(push(0, sample));
  static inline const uint64_t test_sum = bag_sum(sample);
  static inline const uint64_t test_lookup_hit = lookup<uint64_t>(2, 0, names);
  static inline const uint64_t test_lookup_miss =
      lookup<uint64_t>(7, 99, names);
  static inline const uint64_t test_dot = dot(sample, push(5, sample));
};
