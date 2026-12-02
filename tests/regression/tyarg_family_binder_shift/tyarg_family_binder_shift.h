#pragma once
/// @file
/// A type-level binder that leaves no variable in the ML scheme -- a family
/// over propositions, a proof -- still takes an argument position in the Rocq
/// application. Read by list position, such an argument shifts every later type
/// argument onto the wrong scheme variable; read through the schema's binder
/// map, it has no variable at all.
/// - `after_family {A} (P : A -> Prop) {B}` has two scheme variables and three
/// written type arguments. Its head declares only `B`'s `T2`, and its body's
/// annotations are still read in scheme variables: the match on `l` is at
/// `List<T2>`, not at whichever name sits first in the head.
/// - `nil_after_family` mentions `B` only in its result, so a call cannot leave
/// it to deduction and must name it at its own variable.
/// - `Fix_F` and `eq_sig_rect` are the library shapes of the same thing.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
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

struct TyargFamilyBinderShift {
  template <typename B> static B after_family(B d, const List<B> &l) {
    if (std::holds_alternative<typename List<B>::Nil>(l.v())) {
      return d;
    } else {
      const auto &[x, _] = std::get<typename List<B>::Cons>(l.v());
      return x;
    }
  }

  static inline const uint64_t picked = after_family<uint64_t>(
      UINT64_C(7), List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil()));

  template <typename A, typename B> static List<B> nil_after_family(const A &) {
    return List<B>::nil();
  }

  static inline const uint64_t empty_len =
      nil_after_family<uint64_t, bool>(UINT64_C(3)).length();

  template <typename A, typename B, typename F1>
    requires std::is_invocable_r_v<B, F1 &, const A &>
  static B proof_then_type(const A &a, F1 &&f) {
    return f(a);
  }

  static inline const uint64_t applied = proof_then_type<uint64_t, uint64_t>(
      UINT64_C(4), [](uint64_t x) { return x + 1; });
  static uint64_t count_down(uint64_t x);
  static inline const uint64_t counted = count_down(5);
};
