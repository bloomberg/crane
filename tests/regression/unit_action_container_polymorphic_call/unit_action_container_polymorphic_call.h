#pragma once
/// @file
/// A list or an option holding actions that answer `unit`, passed to a function
/// polymorphic in the answer: the container's element is spelled
/// `crane::fn<std::monostate(std::monostate)>`, what the function's
/// `fn<A(std::monostate)>` is at `A := unit`, not `fn<void(..)>`. An action
/// read out of the option is dereferenced before it is called. Expected: `t`
/// prints "ab" and answers 2, `t_option` prints "a" and answers 1.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <memory>
#include <optional>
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

struct UnitActionContainerPolymorphicCall {
  template <typename A>
  static List<A> seqM(const List<crane::fn<A(std::monostate)>> &l) {
    if (std::holds_alternative<typename List<crane::fn<A(std::monostate)>>::Nil>(
            l.v())) {
      return List<A>::nil();
    }
    const auto &[m, r] =
        std::get<typename List<crane::fn<A(std::monostate)>>::Cons>(l.v());
    A x = m(std::monostate{});
    return List<A>::cons(std::move(x), seqM<A>(*r));
  }

  static uint64_t t();

  template <typename A, typename F>
  static A run(const std::optional<crane::fn<A(std::monostate)>> &o, F &&d) {
    return o.has_value() ? (*o)(std::monostate{}) : d(std::monostate{});
  }

  static uint64_t t_option();
};
