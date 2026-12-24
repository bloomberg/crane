#pragma once
/// @file
/// A record that is a field of a class, read through its instance and taken
/// apart: the read is a call, whose answer the match takes by value. Under
/// `CRANE_CHECK_IR` this failed as "a record the plan reads in place is taken
/// apart by value". Found by cranefuzz (FZ_ADT). `t = 2`.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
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

template <typename I, typename A>
concept Obs = requires {
  { I::obs(std::declval<A>()) } -> std::convertible_to<uint64_t>;
  { I::dft() } -> std::convertible_to<A>;
};

struct ClassFieldRecordOwnershipIr {
  struct r {
    uint64_t a;
    List<uint64_t> b;
  };

  struct o {
    static uint64_t obs(r) { return 1; }

    static r dft() {
      return r{1, List<uint64_t>::cons(2, List<uint64_t>::nil())};
    }
  };

  static_assert(Obs<o, r>);
  static inline const uint64_t t = []() {
    auto _cs = o::dft();
    uint64_t q = std::move(_cs).a;
    List<uint64_t> p = std::move(_cs).b;
    return p.length() + q;
  }();
};
