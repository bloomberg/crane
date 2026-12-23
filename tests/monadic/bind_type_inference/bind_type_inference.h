#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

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

struct BindTypeInference {
  template <typename B> static B ignoreAndReturn(const B &b) { return b; }

  static int64_t test1();

  template <typename A, typename B, typename F, typename G>
    requires std::is_invocable_r_v<A, F &> &&
             std::is_invocable_r_v<B, G &, A &&>
  static B transform(F &&ma, G &&f) {
    return f(ma());
  }

  static int64_t test2();

  template <typename A, typename B, typename C, typename F, typename G>
    requires std::is_invocable_r_v<B, F &, const A &> &&
             std::is_invocable_r_v<C, G &, B &&>
  static C nested(const A &a, F &&f, G &&g) {
    return g(f(a));
  }

  static int64_t test3();
  static int64_t test4();
  static List<int64_t> intToList(int64_t n);
  static List<int64_t> test5();
  static int64_t test6();
};
