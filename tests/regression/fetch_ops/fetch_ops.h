#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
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
};

struct ListDef {
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct FetchOps {
  struct state {
    List<uint64_t> rom;
  };

  static uint64_t fetch_byte(const state &s, uint64_t addr);
  static inline const uint64_t fetch_default_test =
      fetch_byte(
          state{List<uint64_t>::cons(
              1, List<uint64_t>::cons(2, List<uint64_t>::nil()))},
          5);
  static uint64_t fetch_byte_direct(const List<uint64_t> &rom_data,
                                    uint64_t addr);
  static inline const uint64_t fetch_in_range_test =
      fetch_byte_direct(List<uint64_t>::of({11, 22, 33}), 1);

  template <typename A> static List<A> drop(uint64_t n, const List<A> &l) {
    if (n == 0) {
      return l;
    }
    uint64_t n_ = n - 1;
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return List<A>::nil();
    }
    const auto &[_, l_] = std::get<typename List<A>::Cons>(l.v());
    return drop<A>(n_, *l_);
  }

  static std::pair<uint64_t, uint64_t>
  fetch_pair(const List<uint64_t> &rom_data, uint64_t addr);
  static inline const uint64_t fetch_pair_test = []() {
    std::pair<uint64_t, uint64_t> p =
        fetch_pair(List<uint64_t>::of({1, 2, 3}), 0);
    return p.first + p.second;
  }();
  static std::optional<std::pair<uint64_t, uint64_t>>
  fetch_window(const List<uint64_t> &rom_data, uint64_t addr);
  static inline const uint64_t fetch_window_test = []() -> uint64_t {
    auto _cs = fetch_window(List<uint64_t>::of({9, 8, 7}), 0);
    if (_cs.has_value()) {
      const std::pair<uint64_t, uint64_t> &p = *_cs;
      const auto &[_, next] = p;
      return next;
    } else {
      return 0;
    }
  }();
  static inline const std::pair<
      std::pair<std::pair<uint64_t, uint64_t>, uint64_t>, uint64_t> t =
      std::make_pair(
          std::make_pair(
              std::make_pair(fetch_default_test, fetch_in_range_test),
              fetch_pair_test),
          fetch_window_test);
};

template <typename A> A ListDef::nth(uint64_t n, const List<A> &l, A default_) {
  if (n == 0) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    }
    const auto &[_, l_] = std::get<typename List<A>::Cons>(l.v());
    return nth<A>(m, *l_, std::move(default_));
  }
}
