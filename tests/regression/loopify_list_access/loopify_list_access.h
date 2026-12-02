#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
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

struct LoopifyListAccess {
  static uint64_t nth(uint64_t n, const List<uint64_t> &l);
  static uint64_t last(const List<uint64_t> &l);
  static uint64_t index_of_aux(uint64_t x, const List<uint64_t> &l,
                               uint64_t idx);
  static uint64_t index_of(uint64_t x, const List<uint64_t> &l);
  static bool member(uint64_t x, const List<uint64_t> &l);
  static uint64_t lookup(uint64_t key,
                         const List<std::pair<uint64_t, uint64_t>> &l);
  static List<uint64_t>
  lookup_all(uint64_t key, const List<std::pair<uint64_t, uint64_t>> &l);

  template <typename F0> static uint64_t find(F0 &&p, const List<uint64_t> &l) {
    // Tail recursion as a loop.
    const List<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
        return 0;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
        if (p(x)) {
          return x;
        }
        cur_l = xs.get();
      }
    }
  }

  static uint64_t count(uint64_t x, const List<uint64_t> &l);

  template <typename F0>
  static uint64_t count_matching(F0 &&p, const List<uint64_t> &l) {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
        if (p(x)) {
          ++_pending;
        }
        cur_l = xs.get();
      }
    }
  }

  static bool elem_at_eq(uint64_t idx, uint64_t val, const List<uint64_t> &l);
  static uint64_t nth_default(uint64_t n, uint64_t default_,
                              const List<uint64_t> &l);
};
