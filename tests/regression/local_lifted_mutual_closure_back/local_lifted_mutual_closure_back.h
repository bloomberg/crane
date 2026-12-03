#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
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
};

/// A lifted local mutual group (`local_lifted_mutual`) whose member `f` passes
/// its partner `g` a lambda over its own callable, and `g` passes it back to
/// `f`. A lambda in a function template has a new closure type in every
/// instantiation, so were `g` to deduce its callable, `f<T1, L1>` would
/// instantiate `g<T1, L2>`, whose callable `f` deduces, whose lambda is `L3`,
/// and so on without end. Of a lifted local group only a self-call was looked
/// at (`detect_non_forwarded_params_fix`); a partner's closure is weighed as a
/// top-level group's is (`closure_feedback_params`,
/// `mutual_lambda_other_instance`): `g` takes a `crane::fn`, `f` keeps
/// deducing.
struct LocalLiftedMutualClosureBack {
  template <typename T1, typename F>
  static uint64_t run_crane_f(F &&h, const T1 y, const uint64_t n0,
                              const uint64_t k) {
    if (n0 == 0) {
      return h(y);
    }
    uint64_t m = n0 - 1;
    return run_crane_g<T1>([=](const T1 &b) { return h(b) + 1; }, y, m, k);
  }

  template <typename T1>
  static uint64_t run_crane_g(const crane::fn<uint64_t(T1)> h, const T1 x,
                              const uint64_t n0, const uint64_t k) {
    if (n0 == 0) {
      return h(x) + k;
    }
    uint64_t m = n0 - 1;
    return run_crane_f<T1>(h, x, m, k);
  }

  static uint64_t run(uint64_t k, uint64_t n);
};
