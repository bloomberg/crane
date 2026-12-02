#pragma once
/// @file
/// `Crane Extraction Implicit` erases an argument a call still passes: it
/// decides the binder's role, not which scheme variable comes from which
/// binder. A declared-implicit binder ahead of a type binder must not take that
/// binder's variable, and one declared on a type binder leaves the variable
/// where type extraction put it.
/// - `sel {A} (tag : bool) {B}` with `tag` implicit: `A` and `B` keep their
/// variables, and `B` is still the result's.
/// - `nil_of {A} (tag : nat) {B}` mentions `B` only in its result, so the call
/// must name it, at `B`'s own variable.
/// - `both {A} (tag : nat) {B}` has `A` declared implicit too.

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

struct TyargImplicitTypeBinder {
  template <typename A, typename B> static B sel(const A &, B b) { return b; }

  static inline const uint64_t selected =
      sel<uint64_t, uint64_t>(UINT64_C(3), UINT64_C(4));

  template <typename A, typename B> static List<B> nil_of(const A &) {
    return List<B>::nil();
  }

  static inline const uint64_t nil_len =
      nil_of<uint64_t, bool>(UINT64_C(3)).length();

  template <typename A, typename B>
  static std::pair<A, B> both(const A &a, const B &b) {
    return std::make_pair(a, b);
  }

  static inline const uint64_t both_fst =
      both<uint64_t, bool>(UINT64_C(2), true).first;
};
