#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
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

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }
};

/// A local mutual group used at two types has type variables of its own, so it
/// is lifted out of `run` to function templates. Every member was lifted under
/// the name of the member the group is projected to, and a member's references
/// to its partners were left as they were: `f` called an undeclared `g`. Each
/// member is lifted to a helper of its own, and reaches its partners as it
/// reaches itself. A partner passed a closure that flows back is
/// `local_lifted_mutual_closure_back`.
struct LocalLiftedMutual {
  template <typename T1, typename F0>
  static uint64_t run_crane_f(F0 &&h, const T1 y, const uint64_t n0,
                              const uint64_t k) {
    if (n0 == 0) {
      return h(y);
    }
    uint64_t m = n0 - 1;
    return run_crane_g<T1>(h, y, m, k) + 1;
  }

  template <typename T1, typename F0>
  static uint64_t run_crane_g(F0 &&h, const T1 x, const uint64_t n0,
                              const uint64_t k) {
    if (n0 == 0) {
      return h(x) + k;
    }
    uint64_t m = n0 - 1;
    return run_crane_f<T1>(h, x, m, k);
  }

  static uint64_t run(uint64_t k, uint64_t n);
};
