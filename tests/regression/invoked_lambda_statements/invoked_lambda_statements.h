#pragma once
/// @file
/// Values that take statements to compute, at each place one can stand: a
/// `let`, a result, an operand; with binders that name each other and the
/// variables around them. None needs a lambda invoked in place, but for an
/// operand that branches.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <memory>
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

struct InvokedLambdaStatements {
  /// Two `let`s of matches binding the same names, one named after a field of
  /// the other.
  static uint64_t two_heads(const List<uint64_t> &l1, const List<uint64_t> &l2);
  /// Pairs taken apart under names the function has.
  static uint64_t shadowed_pairs(uint64_t a, uint64_t b,
                                 std::pair<uint64_t, uint64_t> p,
                                 std::pair<uint64_t, uint64_t> q);
  /// A `let` nested in the value of another, in a branch.
  static uint64_t nested_lets(bool b, const List<uint64_t> &l);
  /// A local fixpoint applied where its result is an operand.
  static uint64_t counted(const List<uint64_t> &l);
  /// An accumulator that is itself on one path.
  static uint64_t kept(uint64_t n, const List<uint64_t> &l,
                       crane::fn<uint64_t(uint64_t)> acc);
  /// A constant whose initialiser takes statements.
  static inline const uint64_t constant = []() {
    List<uint64_t> l =
        List<uint64_t>::cons(4, List<uint64_t>::cons(6, List<uint64_t>::nil()));
    auto go_impl = [](auto &_self_go, const List<uint64_t> &l0) -> uint64_t {
      if (std::holds_alternative<List<uint64_t>::Nil>(l0.v())) {
        return 0;
      } else {
        const auto &[x, r] = std::get<List<uint64_t>::Cons>(l0.v());
        return x + _self_go(_self_go, *r);
      }
    };
    auto go = [&](const List<uint64_t> &l0) -> uint64_t {
      return go_impl(go_impl, l0);
    };
    return go(std::move(l));
  }();
  /// A match after an effect, returned and discarded.
  static uint64_t said(bool b, const List<uint64_t> &l);
};
