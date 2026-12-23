#pragma once
/// @file
/// A match given as an argument whose branches answer functions of two C++
/// types: one a call answering a `crane::fn` (`vhd` at a function type), the
/// other the closure over the last argument of a local fixpoint. The
/// immediately invoked lambda the match becomes states no return type.
/// Expected: compiles; `t1 = 3`, `t2 = 4`. Actual: "return type '(lambda)' must
/// match previous return type 'crane::fn\<nat(nat)\>' when lambda expression
/// has unspecified explicit return type". Found by cranefuzz (FZ_ADT, FZ_MORE).

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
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

struct MatchBranchesBoxedAndFixpointClosure {
  template <typename A> struct vec {
    // TYPES
    struct Vnil {};

    struct Vcons {
      uint64_t n;
      A a1;
      std::shared_ptr<vec<A>> a2;
    };

    using variant_t = std::variant<Vnil, Vcons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    vec() {}

    explicit vec(Vnil _v) : v_(_v) {}

    explicit vec(Vcons _v) : v_(std::move(_v)) {}

    static vec<A> vnil() { return vec<A>(Vnil{}); }

    static vec<A> vcons(uint64_t n, A a1, crane::shared_child_slot<vec<A>> a2) {
      return vec<A>(Vcons{n, std::move(a1), a2.take()});
    }

    // MANIPULATORS
    ~vec() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<vec<A>> {
        if (auto *_alt = std::get_if<Vcons>(&_v)) {
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a2);
          }
        }
        return nullptr;
      };
      std::shared_ptr<vec<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    vec(const vec &) = default;
    vec &operator=(const vec &) = default;
    vec(vec &&) = default;
    vec &operator=(vec &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F>
  static P vec_rect(P vnil0, F &&vcons0, uint64_t, const vec<A> &v) {
    if (std::holds_alternative<typename vec<A>::Vnil>(v.v())) {
      return vnil0;
    }
    const auto &[n0, a, v0] = std::get<typename vec<A>::Vcons>(v.v());
    return vcons0(n0, a, *v0,
                  vec_rect<A, P>(std::move(vnil0), vcons0, n0, *v0));
  }

  template <typename A, typename P, typename F>
  static P vec_rec(P vnil0, F &&vcons0, uint64_t _x, const vec<A> &v) {
    return vec_rect<A, P>(std::move(vnil0), vcons0, _x, v);
  }

  template <typename A> static vec<A> vof(const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return vec<A>::vnil();
    }
    const auto &[x, r] = std::get<typename List<A>::Cons>(l.v());
    return vec<A>::vcons(r->length(), x, vof<A>(*r));
  }

  template <typename A> static A vhd(uint64_t, const vec<A> &v) {
    if (std::holds_alternative<typename vec<A>::Vnil>(v.v())) {
      return crane_any_cast<A>(
          ([]() -> crane::obj { throw std::logic_error("unreachable"); })());
    }
    const auto &[_, x, _] = std::get<typename vec<A>::Vcons>(v.v());
    return x;
  }

  static uint64_t f(const List<uint64_t> &q, uint64_t v);
  static inline const uint64_t t1 = f(List<uint64_t>::nil(), 3);
  static inline const uint64_t t2 =
      f(List<uint64_t>::cons(1, List<uint64_t>::nil()), 3);
};
