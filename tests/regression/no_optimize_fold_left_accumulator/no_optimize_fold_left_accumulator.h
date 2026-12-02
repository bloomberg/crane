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
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, const T1 &x0) const {
    const List<A> &l = *this;
    T1 a0 = x0;
    // Tail recursion as a loop.
    T1 cur_a0 = std::move(a0);
    const List<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(cur_l->v());
        cur_a0 = f(std::move(cur_a0), b);
        cur_l = l0.get();
      }
    }
  }

  uint64_t length() const {
    auto length0_impl = [](auto &_self_length0, const List<A> &l) -> uint64_t {
      if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
        return 0;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(l.v());
        return _self_length0(_self_length0, *l_) + 1;
      }
    };
    const List<A> &l0 = *this;
    return length0_impl(length0_impl, l0);
  }
};

struct NoOptimizeFoldLeftAccumulator {
  static List<uint64_t> rev_(const List<uint64_t> &l);
  static inline const uint64_t result =
      rev_(List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(
              UINT64_C(2),
              List<uint64_t>::cons(UINT64_C(3),
                                   List<uint64_t>::nil()))))
          .length();
};
