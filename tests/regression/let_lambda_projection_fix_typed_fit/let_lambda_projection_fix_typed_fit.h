#pragma once
/// @file
/// Regression: a let-bound lambda `cg` whose body passes a local fix's
/// `option pt` to `oget`, used as `py (cg n)`. The lambda was lowered under the
/// enclosing function's return type (`bool`) rather than its binder's
/// signature, so `oget` was instantiated at `bool` and the fix's `option pt`
/// put in an `option bool` slot, failing the IR check (typed fit, destination,
/// unrelated). A binder stating a signature is now what the lambda returns
/// into: `oget<pt>`, and `t = 1`. Found by cranefuzz (round 46, FZ_GMP
/// FZ_FUN_POLY=0 mode, seed 46004).

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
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

struct LetLambdaProjectionFixTypedFit {
  struct pt {
    uint64_t px;
    bool py;
  };

  template <typename A> static A oget(const std::optional<A> &m, A d) {
    if (m.has_value()) {
      const A &x = *m;
      return x;
    }
    return d;
  }

  static bool z(uint64_t n);
  static inline const uint64_t t = (z(3) ? UINT64_C(1) : UINT64_C(2));
};
