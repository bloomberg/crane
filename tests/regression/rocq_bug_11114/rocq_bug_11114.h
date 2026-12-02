#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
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
};

struct RocqBug11114 {
  struct t {
    // DATA
    uint64_t k;

    // ACCESSORS
    t clone() const { return {k}; }

    // CREATORS
    static t t0(uint64_t k) { return {k}; }
  };

  template <typename P, typename F1>
    requires std::is_invocable_r_v<P, F1 &, const uint64_t &>
  static P t_rect(const List<uint64_t> &, F1 &&f, const t &t0) {
    const auto &[k] = t0;
    return f(k);
  }

  template <typename P, typename F1>
  static P t_rec(const List<uint64_t> &_x, F1 &&f, const t &t0) {
    return t_rect<P>(_x, f, t0);
  }

  struct pkg {
    List<uint64_t> sig_;
    t t_;
  };

  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, const uint64_t &>
  static pkg map(F0 &&f, const pkg &p) {
    return pkg{p.sig_, [&]() {
      const auto &_sv = p.t_;
      const auto &[k] = _sv;
      return t::t0(f(k));
    }()};
  }

  static inline const pkg test_pkg =
      pkg{List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil()),
          t::t0(UINT64_C(2))};
  static inline const pkg test_map =
      map([](uint64_t x) { return x + 1; }, test_pkg);
};
