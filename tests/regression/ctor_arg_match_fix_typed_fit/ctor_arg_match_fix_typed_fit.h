#pragma once
/// @file
/// Regression: a record constructor's argument is a `match` whose branch passes
/// a local fix's `list nat` (with an accumulator) to `hd_or`. A record field
/// was lowered under the enclosing function's return type (`r3`), so the
/// branch's `hd_or` call took `A := r3` from it and the inlined fix's result
/// was put in a `list r3` slot, failing the IR check (typed fit, destination,
/// unrelated). A record field now returns its own value, as a constructor
/// argument does: `hd_or` is instantiated at `nat` and `t = 7`. Found by
/// cranefuzz (round 47, FZ_GMP modes, seeds 47001/47002).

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

struct CtorArgMatchFixTypedFit {
  struct r3 {
    uint64_t ra;
    List<uint64_t> rb;
    bool rc;
  };

  template <typename A> static A hd_or(A d, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return d;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  }

  static r3 f(std::optional<uint64_t> o);
  static inline const uint64_t t =
      f(std::make_optional<uint64_t>(UINT64_C(7))).ra;
};
