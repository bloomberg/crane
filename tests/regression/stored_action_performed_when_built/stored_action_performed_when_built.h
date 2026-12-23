#pragma once
/// @file
/// An action stored in a constructor -- of a list, an option, a pair, a record
/// -- is held suspended there: building the value performs nothing, and each
/// use of the action performs it. Expected: `of_option` prints "xx", `of_pair`
/// "yxx", `of_list` "xyxy" and `of_record` "zxx".

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <iostream>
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

struct StoredActionPerformedWhenBuilt {
  static uint64_t of_option();
  static uint64_t of_pair();
  static void perform(const List<crane::fn<std::monostate(std::monostate)>> &l);
  static uint64_t of_list();

  struct job {
    crane::fn<void(std::monostate)> run_it;
    uint64_t size;
  };

  static uint64_t of_record();
};
