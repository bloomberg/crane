#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <numeric>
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

struct ListDef {
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct PreservesAllPairs {
  struct state {
    List<uint64_t> regs;
    uint64_t acc;
  };

  static uint64_t get_reg(const state &s, uint64_t r);
  static uint64_t nibble_of_nat(uint64_t n);
  static uint64_t get_reg_pair(const state &s, uint64_t r);
  static state execute_add(const state &s, uint64_t r);
  static state execute_ld(const state &s, uint64_t r);
  static state execute_sub(const state &s, uint64_t r);
  static inline const state sample = state{
      List<uint64_t>::cons(
          UINT64_C(2),
          List<uint64_t>::cons(
              UINT64_C(9),
              List<uint64_t>::cons(
                  UINT64_C(4),
                  List<uint64_t>::cons(
                      UINT64_C(7),
                      List<uint64_t>::cons(
                          UINT64_C(8), List<uint64_t>::cons(
                                           UINT64_C(1),
                                           List<uint64_t>::nil())))))),
      UINT64_C(13)};
  static inline const bool add_preserves_pairs =
      get_reg_pair(execute_add(sample, 4), 2) == get_reg_pair(sample, 2);
  static inline const bool ld_preserves_pairs =
      get_reg_pair(execute_ld(sample, 4), 2) == get_reg_pair(sample, 2);
  static inline const bool sub_preserves_pairs =
      get_reg_pair(execute_sub(sample, 4), 2) == get_reg_pair(sample, 2);
  static inline const bool t =
      add_preserves_pairs && ld_preserves_pairs && sub_preserves_pairs;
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
