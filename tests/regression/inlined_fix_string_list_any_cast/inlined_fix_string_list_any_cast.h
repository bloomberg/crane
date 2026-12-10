#pragma once
/// @file
/// Regression: `fold_left` over an empty list whose initial accumulator is a
/// non-recursive local fix applied to string lists. The fix is inlined into a
/// match on its first argument, which Core wraps in a coercion; a coerced
/// scrutinee was always read back from a box, so it was written
/// `List<std::string>(crane::any_cast<List<crane::obj>>( List<std::string>::cons("", ...)))`
/// and aborted with `std::bad_any_cast`. A coerced scrutinee lowered to a value
/// of the very type matched is now matched as it is, and `t = 1`. Found by
/// cranefuzz (round 46, FZ_SEP mode, seed 46009).

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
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

struct InlinedFixStringListAnyCast {
  static inline const uint64_t t =
      (std::holds_alternative<List<std::string>::Nil>(List<std::string>::cons(
           "",
           List<std::string>::cons("a", List<std::string>::nil()))
                                                          .v())
           ? List<std::string>::nil()
           : List<std::string>::cons("b", List<std::string>::nil()))
          .length();
};
