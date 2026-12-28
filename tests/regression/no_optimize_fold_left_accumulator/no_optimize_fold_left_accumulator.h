#pragma once
/// @file
/// Crane bug: with `Unset Crane Extraction Optimize` -- exactly, with the
/// `opt_fix_fun` bit of `Crane Extraction Flag` cleared -- any `fold_left`
/// whose accumulator type differs from the list's element type fails to
/// compile. The standard `fold_left` then stays a lambda around a local
/// fixpoint, is turned into a method of `List`, and its accumulator is declared
/// at the list's own element type, `const A &x1_`, instead of a type parameter
/// of its own: "no matching member function for call to 'fold_left'". A
/// user-written copy is not methodified and compiles.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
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
  T1 fold_left(F &&f, const T1 &x0) const {
    const List<A> &l = *this;
    T1 a0 = x0;
    T1 cur_a0 = std::move(a0);
    const List<A> *cur_l = &l;
    while (const auto *c = std::get_if<Cons>(&cur_l->v())) {
      const auto &[b, l0] = *c;
      cur_a0 = f(std::move(cur_a0), b);
      cur_l = l0.get();
    }
    return cur_a0;
  }

  uint64_t length() const {
    const List<A> &l = *this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *l;
    };

    struct _after_length0 {};

    using _frame = std::variant<_call, _after_length0>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const List<A> &l = *std::get<_call>(_popped).l;
        _stack.pop_back();
        if (std::holds_alternative<Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[_, l_] = std::get<Cons>(l.v());
          _stack.emplace_back(_after_length0{});
          _stack.emplace_back(_call{l_.get()});
        }
      } else {
        _stack.pop_back();
        ++_result;
      }
    }
    return _result;
  }
};

struct NoOptimizeFoldLeftAccumulator {
  static List<uint64_t> rev_(const List<uint64_t> &l);
  static inline const uint64_t result =
      rev_(List<uint64_t>::of({1, 2, 3})).length();
};
