#pragma once
/// @file
/// Crane bug: a local function of type `nat -> nat -> nat`, passed unapplied
/// where a `nat -> (nat -> nat)` is expected, is not curried to the slot. A
/// global, a class method and a `let`-bound `fun a b => ...` are curried there;
/// two other local functions are passed flat:
/// - a `let fix` whose body returns `fun x => ...`, emitted as a flat
/// two-argument lambda, given to `List.map mk l` at `list (nat -> nat)`;
/// - a function parameter `f : nat -> nat -> nat` in `List.map f l`. Both are
/// "no matching member function for call to 'map'".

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

struct LocalFunctionValueNotCurried {
  static List<crane::fn<uint64_t(uint64_t)>> from_fix(const List<uint64_t> &l);

  template <typename F>
    requires std::is_invocable_r_v<uint64_t, const F &, const uint64_t &,
                                   uint64_t &>
  static List<crane::fn<uint64_t(uint64_t)>>
  from_param(F &&f, const List<uint64_t> &l) {
    return l.template map<crane::fn<uint64_t(uint64_t)>>([=](uint64_t _ec0) {
      return [=, f = f](uint64_t _ec1) { return f(_ec0, _ec1); };
    });
  }

  static inline const uint64_t result =
      from_fix(List<uint64_t>::cons(
          1,
          List<uint64_t>::cons(2, List<uint64_t>::nil())))
          .template fold_left<uint64_t>(
              [](uint64_t a, const crane::fn<uint64_t(uint64_t)> &h) {
                return h(a);
              },
              UINT64_C(0)) +
      from_param(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          List<uint64_t>::cons(1,
                               List<uint64_t>::cons(2,
                                                    List<uint64_t>::nil())))
          .template fold_left<uint64_t>(
              [](uint64_t a, const crane::fn<uint64_t(uint64_t)> &h) {
                return h(a);
              },
              UINT64_C(0));
};
