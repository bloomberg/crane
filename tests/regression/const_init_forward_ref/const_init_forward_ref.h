#pragma once
/// @file
/// Crane emits one struct per library but does not order those structs so that
/// a library comes before the libraries that use it. `Coord` uses `Store`, yet
/// the generated header declares `struct Coord` first:
///
/// using tbl = List\<uint64_t\>;
///
/// struct Coord { static inline const tbl table_a =
/// Store::build(List\<uint64_t\>::nil()); };
///
/// struct Store { static tbl build(const List\<uint64_t\> \&t); };
///
/// so compiling it gives
///
/// error: use of undeclared identifier 'Store'
///
/// Two controls pin down the trigger.
///
/// Making `table_a` a function instead of a constant still emits the two
/// structs in the same wrong order, but compiles, because function bodies are
/// emitted out of line after every struct. Only a constant is exposed, since
/// its initialiser runs inside the struct body.
///
/// Annotating `table_a` with `list nat` rather than with `Store`'s alias `tbl`
/// makes Crane emit `struct Store` first and the header compiles. The alias is
/// what misleads the ordering: it is hoisted above both structs, so it resolves
/// fine on its own, and naming it appears to satisfy `Coord`'s dependency on
/// `Store` even though the initialiser also needs `Store`'s struct to be
/// complete.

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

using tbl = List<uint64_t>;

struct Store {
  static tbl build(const List<uint64_t> &t);
};

struct Coord {
  static inline const tbl table_a = Store::build(List<uint64_t>::nil());
};

const uint64_t answer = Coord::table_a.length();
