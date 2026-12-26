#pragma once
/// @file
/// Crane bug: a global whose only binder is a type, passed for a rank-2
/// argument `forall A, P A []`, is called as a function.
/// `base (A : Type) : nat := 0` erases its binder and becomes the constant
/// `static constexpr uint64_t base`, but the adapter written for the argument
/// is `[]() -> uint64_t { return base(); }`: "called object type 'uint64_t' is
/// not a function or function pointer". `step`, which keeps value parameters,
/// is adapted correctly.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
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

  template <typename U>
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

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

struct TypeOnlyGlobalAsRank2Argument {
  template <typename P, typename A, typename F>
  static P grect(const P &f, F &&f0, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return f;
    }
    const auto &[x, t] = std::get<typename List<A>::Cons>(l.v());
    return crane_any_cast<P>(f0(x, *t, grect<P, A>(f, f0, *t)));
  }

  template <typename A>
  static uint64_t step(const A &, const List<A> &, uint64_t k) {
    return k + 1;
  }

  static constexpr uint64_t base = 0;

  template <typename A> static uint64_t len(const List<A> &l) {
    return grect<uint64_t, A>(
        base,
        [](const auto &a0, const auto &a1, const uint64_t &a2) -> uint64_t {
          return step<crane::obj>(crane_convert<crane::obj>(a0),
                                  crane_convert<List<crane::obj>>(a1),
                                  std::forward<decltype(a2)>(a2));
        },
        l);
  }

  static inline const uint64_t result = len<bool>(
      List<bool>::cons(true, List<bool>::cons(true, List<bool>::nil())));
};
