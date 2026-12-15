#pragma once
/// @file
/// A `let res := field r in` alias of a record field (found in qedb's
/// `run_statement`), read after an erased-itree action whose closure also reads
/// `r`. The alias is a reference into `r` (`const auto &res = r.lines;`), so
/// its reads are reads of `r`: the closure, made whether or not `b` holds, must
/// not take `r` by move while `res` is still read. `step b` writes "a" then "b"
/// for both `b`.

#include "crane_fn.h"
#include <alias_moved_into_closure_helper.h>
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

void out(const std::string &s);

struct AliasMovedIntoClosure {
  struct report {
    List<std::string> lines;
    std::string tag;
  };

  static report mk(uint64_t n);

  template <typename F> static void when(bool b, F &&t) {
    if (b) {
      t(std::monostate{});
    }
  }

  static void outs(const List<std::string> &ls);
  static uint64_t step(bool b, uint64_t n);
};
