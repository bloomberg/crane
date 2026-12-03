#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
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
};

struct LoopifyMatchArg {
  enum class Cell { WALL, EMPTY, DOT };

  template <typename P> static P cell_rect(P wall, P empty, P dot, Cell c) {
    switch (c) {
    case Cell::WALL: {
      return wall;
    }
    case Cell::EMPTY: {
      return empty;
    }
    case Cell::DOT: {
      return dot;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P cell_rec(P wall, P empty, P dot, Cell c) {
    return cell_rect<P>(std::move(wall), std::move(empty), std::move(dot), c);
  }

  /// Count the number of `Dot` cells in a list. The match on `c` inside the
  /// `Cons` branch triggers bug 2.
  static uint64_t count_dots(const List<Cell> &xs);
  /// A plain recursive length — triggers bug 1 (missing \<vector\>) when
  /// loopify converts it to an explicit-stack loop.
  static uint64_t my_length(const List<Cell> &xs);
};
