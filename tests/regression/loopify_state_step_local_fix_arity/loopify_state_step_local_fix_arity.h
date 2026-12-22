#pragma once
/// @file
/// Under `Loopify`, `f` calls itself after a bind of a state monad whose first
/// step returns a local fixpoint's result as the state. The bind is unfolded,
/// and the fixpoint keeps the parameter it does not read, which its type counts
/// and every call passes. Expected: `t = 2`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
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
};

struct LoopifyStateStepLocalFixArity {
  template <typename Z, typename A> using St = crane::fn<std::pair<A, Z>(Z)>;

  template <typename Z, typename A, typename B>
  static St<Z, B> bind(std::type_identity_t<St<Z, A>> m,
                       std::type_identity_t<crane::fn<St<Z, B>(A)>> f0) {
    return [=, f0 = std::move(f0), m = std::move(m)](const Z &z) {
      auto [a, z1] = m(z);
      return crane::apply2(f0, std::move(a), std::move(z1));
    };
  }

  static uint64_t f(uint64_t t0);
  static inline const uint64_t t = f(2);
};
