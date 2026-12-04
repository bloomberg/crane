#pragma once
/// @file
/// Regression: a recursive function whose body applies a local fixpoint `any`
/// that calls back into the outer function (qedb's LIKE matcher,
/// `Contracts/Operators.v`'s `like_bytes`) is loopified to one frame stack
/// adopting `any` as a second entry. `any`'s own call ended a branch of a match
/// that was an argument of `||`: Normalize bound the match to a temporary but,
/// the body of a local fixpoint having no known type, did not copy what follows
/// into its branches, so the call stayed in a lambda invoked in place, where no
/// frame resumes after it, and the machine left it calling `_adopted_any`,
/// which nothing declares. Normalize now reads a lambda's and a local
/// fixpoint's body at the type it returns, so the call is let-bound in the
/// branch and the machine pushes a frame for it; a fixpoint whose call still
/// runs in a lambda invoked in place is not adopted, and a machine leaving such
/// a call is not made. `matches2` calls `any` twice.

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

struct LoopifyLocalFixInFrame {
  static bool matches(const List<uint64_t> &p, const List<uint64_t> &t);
  static inline const bool m = matches(
      List<uint64_t>::cons(0, List<uint64_t>::nil()),
      List<uint64_t>::cons(1, List<uint64_t>::cons(2, List<uint64_t>::nil())));
  static bool matches2(const List<uint64_t> &p, const List<uint64_t> &t);
  static inline const bool m2 = matches2(
      List<uint64_t>::cons(0, List<uint64_t>::nil()),
      List<uint64_t>::cons(1, List<uint64_t>::cons(2, List<uint64_t>::nil())));
  static constexpr bool m3 = false;
};
