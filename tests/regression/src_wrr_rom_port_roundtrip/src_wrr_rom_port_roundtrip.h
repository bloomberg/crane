#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <numeric>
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

struct SrcWrrRomPortRoundtrip {
  template <typename A>
  static List<A> update_nth(uint64_t n, const A &x, const List<A> &l) {
    if (n == 0) {
      if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
        return List<A>::nil();
      }
      const auto &[_, xs] = std::get<typename List<A>::Cons>(l.v());
      return List<A>::cons(x, crane::shared_child(xs));
    } else {
      uint64_t n_ = n - 1;
      if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
        return List<A>::nil();
      }
      const auto &[y, ys] = std::get<typename List<A>::Cons>(l.v());
      return List<A>::cons(y, update_nth<A>(n_, x, *ys));
    }
  }

  struct state {
    List<uint64_t> regs;
    uint64_t acc;
    List<uint64_t> rom_ports;
    uint64_t sel_rom;
  };

  static uint64_t get_reg(const state &s, uint64_t r);
  static uint64_t get_reg_pair(const state &s, uint64_t r);
  static state execute_src(const state &s, uint64_t r);
  static state execute_wrr(const state &s);
  static inline const state sample =
      state{List<uint64_t>::of({0, 0, 2, 11, 0, 0}), 13,
            List<uint64_t>::of({1, 2, 7, 4}), 0};
  static inline const state after_src = execute_src(sample, 3);
  static inline const state after_wrr = execute_wrr(after_src);
  static inline const bool t =
      ListDef::nth<uint64_t>(after_src.sel_rom, after_wrr.rom_ports, 0) == 13;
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
