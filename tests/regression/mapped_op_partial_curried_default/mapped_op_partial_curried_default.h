#pragma once
/// @file
/// Regression: a variant of round 24's `mapped_op_curried_element`. An
/// operation mapping that mixes a value of its type variable with a stored
/// element (`mb_get : maybe A -> A -> A` as
/// <tt>_m\.has_value() \? *_m : _d</tt>, over `maybe` mapped to
/// `std::optional`), at `A := nat -> nat -> nat`, as `map`'s function:
/// `map (mb_get m (fun x _ => x)) l`. The call took `A`'s grouping from `map`'s
/// slot (curried), so the default was built
/// `crane::fn<crane::fn<uint64_t(uint64_t)>(uint64_t)>` against the flat stored
/// element ("incompatible operand types"), and the result was applied to one
/// argument as if curried. A variable a named value's type fixes inside a type
/// constructor (`m : maybe A`) now keeps its own grouping, and the call, which
/// fills the operation, is made once and regrouped into the slot. The same held
/// for a plain `mb_get`. `result = 1303`. Found by cranefuzz (round 44/45,
/// FZ_FUN_POLY=0, seed 45006).

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct MappedOpPartialCurriedDefault {
  static List<crane::fn<uint64_t(uint64_t)>>
  fs(const std::optional<crane::fn<uint64_t(uint64_t, uint64_t)>> &m,
     const List<uint64_t> &l);
  static uint64_t
  total(const std::optional<crane::fn<uint64_t(uint64_t, uint64_t)>> &m);
  static inline const uint64_t result =
      total(std::optional<crane::fn<uint64_t(uint64_t, uint64_t)>>{
          crane::fn<uint64_t(uint64_t, uint64_t)>(
              [](uint64_t _x0, uint64_t _x1) -> uint64_t {
                return _x0 + _x1;
              })}) *
      100 +
      total(std::optional<crane::fn<uint64_t(uint64_t, uint64_t)>>{});
};
