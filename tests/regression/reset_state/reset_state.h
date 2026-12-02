#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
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

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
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
        UINT64_C(9), List<uint64_t>::cons(
                         UINT64_C(1), List<uint64_t>::cons(
                                          UINT64_C(2), List<uint64_t>::nil())),
        true, UINT64_C(55),
        List<uint64_t>::cons(
            UINT64_C(8),
            List<uint64_t>::cons(UINT64_C(7), List<uint64_t>::nil())),
        List<uint64_t>::cons(
            UINT64_C(3),
            List<uint64_t>::cons(
                UINT64_C(4),
                List<uint64_t>::cons(UINT64_C(5), List<uint64_t>::nil()))),
        List<uint64_t>::cons(
            UINT64_C(10),
            List<uint64_t>::cons(UINT64_C(11), List<uint64_t>::nil()))};
    state_full s_ = reset_state_full(s);
    return s_.acc + ListDef::nth<uint64_t>(1, s_.ram_sys, UINT64_C(0)) +
           ListDef::nth<uint64_t>(0, s_.rom, UINT64_C(0)) + s_.stack.length();
  }();
  static state_minimal reset_state_minimal(const state_minimal &s);
  static inline const uint64_t pc_clear_test =
      reset_state_minimal(state_minimal{
          List<uint64_t>::cons(
              UINT64_C(1),
              List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())),
          true, UINT64_C(99),
          List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil()),
          List<uint64_t>::cons(
              UINT64_C(4),
              List<uint64_t>::cons(UINT64_C(5),
                                   List<uint64_t>::nil()))})
          .pc_minimal;
  static inline const std::pair<uint64_t, uint64_t> t =
      std::make_pair(memory_preserve_test, pc_clear_test);
};

template <typename A> A ListDef::nth(uint64_t n, const List<A> &l, A default_) {
  if (n == 0) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
      return x;
    }
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[_, l_] = std::get<typename List<A>::Cons>(l.v());
      return nth<A>(m, *l_, std::move(default_));
    }
  }
}
