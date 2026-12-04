#pragma once
/// @file
/// Crane bug, found moving qedb's backend onto its own IR: `prefixed k l1` is a
/// `consumer`, a two-argument function type, written as a one-argument lambda
/// `fun l2 => k (l1 ++ l2)`. The C++ lambda took one argument and called
/// `k(l1.app(std::move(l2)))`, so `k` got one of its two arguments and the
/// lambda did not convert to `consumer`. Lowering read a function alias as no
/// arrows at all in three places: the lambda's slot (a return slot stated no
/// Core type, and the arity check did not unfold the alias), the arity of a
/// local callee typed by the alias, and the self-call of a local fixpoint whose
/// codomain is the alias, which was flattened past the fixpoint's own
/// parameters. Each now unfolds it: the lambda binds the alias's missing
/// parameters, a local applied to fewer arguments than the alias takes leaves a
/// closure, and a self-call applies what the fixpoint returns to the arguments
/// past its parameters.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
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

  /// Concatenation of two lists.
  List<A> app(List<A> m0) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m0);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct PartialArgumentInLambda {
  using consumer = crane::fn<uint64_t(List<uint64_t>, uint64_t)>;
  static consumer prefixed(consumer k, List<uint64_t> l1);
  static uint64_t sum_with(const List<uint64_t> &l, uint64_t n);
  static inline const uint64_t m =
      prefixed(sum_with, List<uint64_t>::cons(1, List<uint64_t>::nil()))(
          List<uint64_t>::cons(2, List<uint64_t>::nil()), UINT64_C(3));
  /// An alias of a three-argument function, given one and two binders.
  using c3 = crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)>;
  static uint64_t sum3(uint64_t a, uint64_t b, uint64_t c);
  static c3 one_binder(c3 k);
  static c3 two_binders(c3 k);
  static inline const uint64_t m1 =
      one_binder(sum3)(UINT64_C(1), UINT64_C(2), UINT64_C(3));
  static inline const uint64_t m2 =
      two_binders(sum3)(UINT64_C(1), UINT64_C(2), UINT64_C(3));
  /// A lambda passed where a parameter is typed by the alias.
  static uint64_t app3(const c3 &f);
  static inline const uint64_t m3 = app3(
      [](uint64_t a, uint64_t x, uint64_t x0) { return sum3(a + 1, x, x0); });
  /// A local typed by the alias, applied to one of its two arguments.
  static consumer under(const consumer &k, const List<uint64_t> &l1);
  static inline const uint64_t m4 = under(
      sum_with, List<uint64_t>::cons(1, List<uint64_t>::nil()))(
      List<uint64_t>::cons(2, List<uint64_t>::cons(5, List<uint64_t>::nil())),
      UINT64_C(3));
  /// A local fixpoint returning the alias.
  static inline const uint64_t m5 = []() {
    return []() {
      auto go_impl = [](auto &_self_go, uint64_t n) -> consumer {
        if (n == 0) {
          return sum_with;
        } else {
          uint64_t n_ = n - 1;
          return [=](const List<uint64_t> &l, uint64_t x) {
            return _self_go(_self_go, n_)(List<uint64_t>::cons(0, l), x);
          };
        }
      };
      auto go = [=, go_impl = std::move(go_impl)](uint64_t n) -> consumer {
        return go_impl(go_impl, n);
      };
      return go(UINT64_C(3))(List<uint64_t>::cons(1, List<uint64_t>::nil()),
                             UINT64_C(2));
    }();
  }();
};
