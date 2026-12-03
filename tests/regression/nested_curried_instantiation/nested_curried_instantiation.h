#pragma once
/// @file
/// Found by Ephyra round 28. A list literal of lambdas whose element type is a
/// function transformer, `(nat -> nat) -> nat -> nat`, passed to a polymorphic
/// function (`hd_or`) whose result is the step of `twice`. The call wrote its
/// type argument the way the step's slot groups it,
/// `List<crane::fn<crane::fn<uint64_t(uint64_t)>(crane::fn<...>)>>`, but each
/// element lambda was written flat, taking
/// `(crane::fn<uint64_t (uint64_t)>, uint64_t)`, and did not convert ("no
/// viable conversion"). `result2` showed the same with a plain two-argument
/// element type under `map`; `result3` a `fold_left` step at the transformer
/// type, built flat while the member `fold_left`'s template argument was
/// curried ("no matching member function for call to 'fold_left'").
///
/// Fixed: a call's instantiation is read once, each variable at its
/// instantiation with a function type grouped as the call's expected result
/// writes it (`Calls.grouped_instantiation`), and every argument is built at
/// its parameter at that grouping where the two are one type grouped otherwise
/// (`Calls.grouped_parameter`, in `Calls.argument_position`), a methodified
/// callee's receiver variables included; a constructor field at a variable is
/// built at the constructor's written type argument
/// (`Constructors.regular_field`).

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

struct NestedCurriedInstantiation {
  template <typename A> static A hd_or(A d, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return d;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  }

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A> &&
             std::is_invocable_r_v<A, F &, const A &>
  static A twice(F &&f, const A &x) {
    return f(f(x));
  }

  static inline const uint64_t result = []() {
    return twice<crane::fn<uint64_t(uint64_t)>>(
        hd_or<crane::fn<
            crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>(
            [](crane::fn<uint64_t(uint64_t)>) {
              return [](uint64_t n) { return n; };
            },
            List<crane::fn<
                crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>::cons(
                [](crane::fn<uint64_t(uint64_t)> g) {
                  return [=, g = std::move(g)](uint64_t n) { return g(n) + 1; };
                },
                List<crane::fn<crane::fn<uint64_t(uint64_t)>(
                    crane::fn<uint64_t(uint64_t)>)>>::nil())),
        [](uint64_t n) { return n * 2; })(UINT64_C(3));
  }();
  /// No transformer needed: a two-argument element, `bool -> nat -> nat`, at an
  /// instantiation `map` reads as `bool -> (nat -> nat)`.
  static inline const uint64_t result2 = []() {
    return List<bool>::cons(true,
                            List<bool>::cons(false,
                                             List<bool>::nil()))
        .template map<crane::fn<uint64_t(uint64_t)>>(hd_or<
            crane::fn<crane::fn<uint64_t(uint64_t)>(bool)>>(
            [](bool) {
              return [](uint64_t n) { return n; };
            },
            List<crane::fn<crane::fn<uint64_t(uint64_t)>(bool)>>::cons(
                [](bool b) {
                  return [=](uint64_t n) -> uint64_t {
                    if (b) {
                      return n * 10;
                    } else {
                      return n;
                    }
                  };
                },
                List<crane::fn<crane::fn<uint64_t(uint64_t)>(bool)>>::nil())))
        .template fold_left<uint64_t>(
            [](uint64_t a, const crane::fn<uint64_t(uint64_t)> &f) {
              return a + f(UINT64_C(4));
            },
            UINT64_C(0));
  }();
  /// The same under a fold: `fold_left`'s step, at the transformer type, takes
  /// its accumulator and returns its result at the curried type the member
  /// `fold_left`'s template argument writes.
  static inline const uint64_t result3 = []() {
    return twice<crane::fn<uint64_t(uint64_t)>>(
        [](crane::fn<uint64_t(uint64_t)> g) {
          return [=, g = std::move(g)](uint64_t n) { return g(n) + 2; };
        },
        [](uint64_t n) { return n; })(UINT64_C(3));
  }();
};
