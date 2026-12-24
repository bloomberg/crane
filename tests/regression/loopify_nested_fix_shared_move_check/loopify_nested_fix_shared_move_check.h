#pragma once
/// @file
/// `Loopify` with `SharedVariant`. The frame of the inner loop `go` saves the
/// list `l` and its tail `r`, `_call_go{.., std::move(l), r}`: `r` is a
/// reference into the node of `l`, which is counted, and which the new frame
/// holds as it reads `r`. Under `CRANE_CHECK_IR` this was reported as a read of
/// a moved value. Found by cranefuzz (FZ_LIB FZ_SEP). `t = 8`.

#include "crane_variant.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <ranges>
#include <utility>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    crane::shared_box<List<A>> l;
  };

  using variant_t = crane::shared_variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, List<A> l) {
    return List<A>(
        Cons{std::move(a), crane::shared_box<List<A>>::make(std::move(l))});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = crane::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

struct LoopifyNestedFixSharedMoveCheck {
  static uint64_t g(const List<uint64_t> &l, const List<uint64_t> &a);
  static inline const uint64_t t = g(
      List<uint64_t>::of({1, 2, 3}),
      List<uint64_t>::cons(4, List<uint64_t>::cons(5, List<uint64_t>::nil())));
};
