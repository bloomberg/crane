#pragma once
/// @file
/// `Set Crane Loopify`: an enum `switch` with a `default` branch (`| _ => ...`)
/// inside a tail-modulo-cons loop rewrites that branch as well, rather than
/// leaving a raw `return` that exits the loop and drops the prefix built so
/// far.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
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

  /// Head and tail.
  A hd(A default_) const {
    if (std::holds_alternative<Nil>(this->v())) {
      return default_;
    }
    const auto &[x, _] = std::get<Cons>(this->v());
    return x;
  }
};

enum class Comparison { EQ, LT, GT };

struct LoopifyDefault {
  static List<uint64_t> merge_steps(uint64_t n, const List<uint64_t> &xs,
                                    const List<uint64_t> &ys);
  static uint64_t sum(const List<uint64_t> &l);
  static uint64_t len(const List<uint64_t> &l);
  static inline const List<uint64_t> merged = merge_steps(
      6, List<uint64_t>::of({1, 3, 5}), List<uint64_t>::of({2, 4, 6}));
  static inline const uint64_t merged_len = len(merged);
  static inline const uint64_t merged_sum = sum(merged);
  static inline const uint64_t merged_head = merged.hd(UINT64_C(99));
};
