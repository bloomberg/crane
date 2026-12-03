#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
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

struct ListDef {
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct ResetState {
  struct state_full {
    uint64_t acc;
    List<uint64_t> regs_full;
    bool carry;
    uint64_t pc_full;
    List<uint64_t> stack;
    List<uint64_t> ram_sys;
    List<uint64_t> rom;
  };

  struct state_minimal {
    List<uint64_t> regs_minimal;
    bool carry_minimal;
    uint64_t pc_minimal;
    List<uint64_t> ram_sys_minimal;
    List<uint64_t> rom_minimal;
  };

  static state_full reset_state_full(const state_full &s);
  static inline const uint64_t memory_preserve_test = []() {
    state_full s = state_full{
        9,
        List<uint64_t>::cons(1, List<uint64_t>::cons(2, List<uint64_t>::nil())),
        true, 55,
        List<uint64_t>::cons(8, List<uint64_t>::cons(7, List<uint64_t>::nil())),
        List<uint64_t>::of({3, 4, 5}),
        List<uint64_t>::cons(10,
                             List<uint64_t>::cons(11, List<uint64_t>::nil()))};
    state_full s_ = reset_state_full(s);
    return s_.acc + ListDef::nth<uint64_t>(1, s_.ram_sys, 0) +
           ListDef::nth<uint64_t>(0, s_.rom, 0) + s_.stack.length();
  }();
  static state_minimal reset_state_minimal(const state_minimal &s);
  static inline const uint64_t pc_clear_test =
      reset_state_minimal(state_minimal{
          List<uint64_t>::cons(1,
                               List<uint64_t>::cons(2, List<uint64_t>::nil())),
          true, 99, List<uint64_t>::cons(3, List<uint64_t>::nil()),
          List<uint64_t>::cons(4,
                               List<uint64_t>::cons(5,
                                                    List<uint64_t>::nil()))})
          .pc_minimal;
  static inline const std::pair<uint64_t, uint64_t> t =
      std::make_pair(memory_preserve_test, pc_clear_test);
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
