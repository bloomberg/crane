#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <type_traits>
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

struct LoopifyAdvancedPatterns {
  static uint64_t len_impl(const List<uint64_t> &l);
  static List<uint64_t> as_guard(const List<uint64_t> &l);
  static uint64_t multi_guard(const List<uint64_t> &l);
  static uint64_t four_elem(const List<uint64_t> &l);
  static uint64_t nested_pattern(
      const List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>> &l);
  static uint64_t guard_accum(uint64_t acc, const List<uint64_t> &l);
  static List<uint64_t> cons_computed(uint64_t n, const List<uint64_t> &l);

  struct shape {
    // TYPES
    struct Circle {
      uint64_t a0;
    };

    struct Square {
      uint64_t a0;
    };

    struct Triangle {
      uint64_t a0;
    };

    using variant_t = std::variant<Circle, Square, Triangle>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    shape() {}

    explicit shape(Circle _v) : v_(std::move(_v)) {}

    explicit shape(Square _v) : v_(std::move(_v)) {}

    explicit shape(Triangle _v) : v_(std::move(_v)) {}

    static shape circle(uint64_t a0) { return shape(Circle{a0}); }

    static shape square(uint64_t a0) { return shape(Square{a0}); }

    static shape triangle(uint64_t a0) { return shape(Triangle{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F0, typename F1, typename F2>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F1 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F2 &, const uint64_t &>
  static P shape_rect(F0 &&f, F1 &&f0, F2 &&f1, const shape &s) {
    if (std::holds_alternative<shape::Circle>(s.v())) {
      const auto &[n] = std::get<shape::Circle>(s.v());
      return f(n);
    } else if (std::holds_alternative<shape::Square>(s.v())) {
      const auto &[n] = std::get<shape::Square>(s.v());
      return f0(n);
    } else {
      const auto &[n] = std::get<shape::Triangle>(s.v());
      return f1(n);
    }
  }

  template <typename P, typename F0, typename F1, typename F2>
  static P shape_rec(F0 &&f, F1 &&f0, F2 &&f1, const shape &s) {
    return shape_rect<P>(f, f0, f1, s);
  }

  static uint64_t extract_value(const shape &s);
  static uint64_t sum_shapes(const List<shape> &l);
  static std::pair<std::pair<uint64_t, uint64_t>, uint64_t>
  count_by_shape(const List<shape> &l);
  static List<uint64_t> replace_at(uint64_t idx, uint64_t value,
                                   const List<uint64_t> &l);
};
