#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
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

struct ClosuresInData {
  /// A list of functions: successor, doubling, and squaring.
  static inline const List<crane::fn<uint64_t(uint64_t)>> fn_list =
      List<crane::fn<uint64_t(uint64_t)>>::of({
          [](uint64_t x) { return x + 1; },
          [](uint64_t x) { return x + x; },
          [](uint64_t x) { return x * x; }});
  /// `apply_all fns x` applies every function in @p fns to @p x, returning the
  /// list of results.
  static List<uint64_t>
  apply_all(const List<crane::fn<uint64_t(uint64_t)>> &fns, uint64_t x);

  /// A pair of invertible transformations: `ClosuresInData::forward` and
  /// `ClosuresInData::backward`.
  struct transform {
    crane::fn<uint64_t(uint64_t)> forward;
    crane::fn<uint64_t(uint64_t)> backward;
  };

  /// A transform that doubles via addition and halves via division.
  static inline const transform double_transform = transform{
      [](uint64_t x) { return x + x; },
      [](uint64_t x) { return x / 2; }};
  static uint64_t apply_forward(const transform &t, uint64_t x);
  static uint64_t apply_backward(const transform &t, uint64_t x);
  /// `compose_all fns x` folds @p fns left, threading @p x through each
  /// function in sequence.
  static uint64_t compose_all(const List<crane::fn<uint64_t(uint64_t)>> &fns,
                              uint64_t x);
  /// A pipeline of transformations: increment, double, then add 10.
  static inline const List<crane::fn<uint64_t(uint64_t)>> pipeline =
      List<crane::fn<uint64_t(uint64_t)>>::of({
          [](uint64_t x) { return x + 1; },
          [](uint64_t x) { return x * 2; },
          [](uint64_t x) { return x + 10; }});
  /// `maybe_apply mf x` applies function @p mf to @p x if present, otherwise
  /// returns @p x unchanged.
  static uint64_t
  maybe_apply(const std::optional<crane::fn<uint64_t(uint64_t)>> &mf,
              uint64_t x);
  static inline const List<uint64_t> test_apply_all = apply_all(fn_list, 5);
  static inline const uint64_t test_forward =
      apply_forward(double_transform, 7);
  static inline const uint64_t test_backward =
      apply_backward(double_transform, 14);
  static inline const uint64_t test_compose = compose_all(pipeline, 3);
  static inline const uint64_t test_maybe_some = maybe_apply(
      std::make_optional<crane::fn<uint64_t(uint64_t)>>(
          crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x + 1; })),
      41);
  static inline const uint64_t test_maybe_none =
      maybe_apply(std::optional<crane::fn<uint64_t(uint64_t)>>(), 42);
};
