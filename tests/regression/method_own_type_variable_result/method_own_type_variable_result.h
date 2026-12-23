#pragma once
/// @file
/// The result of a member function polymorphic in types of its own, used at an
/// inductive, a function, a `bool` and an `option`: a value of that type, not a
/// box. Expected: `t1` to `t9` are 5, 8, 4, 1, false, 7, 1, 7, 7.

#include "crane_fn.h"
#include "saturating.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <type_traits>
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

struct MethodOwnTypeVariableResult {
  struct d {
    // DATA
    uint64_t a0;

    // ACCESSORS
    d clone() const { return {a0}; }

    // CREATORS
    static d k0(uint64_t a0) { return {a0}; }

    template <typename P, typename F> P d_rec(F &&k0) const {
      return this->template d_rect<P>(k0);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P d_rect(F &&k0) const {
      const auto &[n] = *this;
      return k0(n);
    }
  };

  struct e {
    // TYPES
    struct E0 {};

    struct F {
      uint64_t a0;
    };

    using variant_t = std::variant<E0, F>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e() {}

    explicit e(E0 _v) : v_(_v) {}

    explicit e(F _v) : v_(std::move(_v)) {}

    static e e0() { return e(E0{}); }

    static e f(uint64_t a0) { return e(F{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename A> A twice(A a, A b) const {
      return this->template choose<A>(this->template choose<A>(a, b),
                                      this->template choose<A>(b, a));
    }

    template <typename A, typename G> A ap(G &&f) const {
      if (std::holds_alternative<E0>(this->v())) {
        return f(UINT64_C(0));
      }
      const auto &[n] = std::get<F>(this->v());
      return f(n);
    }

    template <typename A, typename B, typename G>
      requires std::is_invocable_r_v<B, G &, const A &>
    B pick(const A &a, B b, G &&f) const {
      if (std::holds_alternative<E0>(this->v())) {
        return f(a);
      }
      return b;
    }

    template <typename A> A choose(A a, A b) const {
      if (std::holds_alternative<E0>(this->v())) {
        return a;
      }
      return b;
    }

    template <typename P, typename G> P e_rec(P e0, G &&f) const {
      return this->template e_rect<P>(std::move(e0), f);
    }

    template <typename P, typename G>
      requires std::is_invocable_r_v<P, G &, const uint64_t &>
    P e_rect(P e0, G &&f) const {
      if (std::holds_alternative<E0>(this->v())) {
        return e0;
      }
      const auto &[n] = std::get<F>(this->v());
      return f(n);
    }
  };

  template <typename A> struct r3 {
    // TYPES
    struct R0 {};

    struct R1 {
      A a0;
    };

    using variant_t = std::variant<R0, R1>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    r3() {}

    explicit r3(R0 _v) : v_(_v) {}

    explicit r3(R1 _v) : v_(std::move(_v)) {}

    static r3<A> r0() { return r3<A>(R0{}); }

    static r3<A> r1(A a0) { return r3<A>(R1{std::move(a0)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename T1, typename F> T1 r3_rec(T1 r0, F &&r1) const {
      return this->template r3_rect<T1>(std::move(r0), r1);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    T1 r3_rect(T1 r0, F &&r1) const {
      if (std::holds_alternative<R0>(this->v())) {
        return r0;
      }
      const auto &[a] = std::get<R1>(this->v());
      return r1(a);
    }
  };

  static inline const uint64_t t1 = []() {
    auto &&_sv = e::e0().template choose<r3<List<uint64_t>>>(
        r3<List<uint64_t>>::r1(List<uint64_t>::cons(5, List<uint64_t>::nil())),
        r3<List<uint64_t>>::r0());
    if (std::holds_alternative<r3<List<uint64_t>>::R0>(_sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[l] = std::get<r3<List<uint64_t>>::R1>(_sv.v());
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        return UINT64_C(1);
      } else {
        const auto &[n, _] = std::get<List<uint64_t>::Cons>(l.v());
        return n;
      }
    }
  }();
  static inline const uint64_t t2 = []() {
    auto &&_sv =
        e::f(1).template pick<uint64_t, List<uint64_t>>(
            UINT64_C(3), List<uint64_t>::cons(
                             8, List<uint64_t>::cons(9, List<uint64_t>::nil())),
            [](uint64_t n) {
              return List<uint64_t>::cons(n, List<uint64_t>::nil());
            });
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[n, _] = std::get<List<uint64_t>::Cons>(_sv.v());
      return n;
    }
  }();
  static inline const uint64_t t3 = []() {
    auto &&_sv =
        e::f(4).template ap<List<uint64_t>>([](uint64_t n) {
          return List<uint64_t>::cons(
              n, List<uint64_t>::cons(n, List<uint64_t>::nil()));
        });
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[n, _] = std::get<List<uint64_t>::Cons>(_sv.v());
      return n;
    }
  }();
  static inline const uint64_t t4 = []() {
    auto &&_sv =
        e::f(4)
            .template twice<List<uint64_t>>(
                List<uint64_t>::cons(1, List<uint64_t>::nil()),
                List<uint64_t>::cons(2, List<uint64_t>::nil()));
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[n, _] = std::get<List<uint64_t>::Cons>(_sv.v());
      return n;
    }
  }();
  static inline const bool t5 =
      (e::e0().template choose<bool>(true, false) ? false : true);
  static inline const uint64_t t6 =
      e::e0().template choose<crane::fn<uint64_t(uint64_t)>>(
          [](uint64_t x) { return x + 1; },
          [](uint64_t _x0) -> uint64_t {
            return crane::saturating_sub(_x0, UINT64_C(1));
          })(UINT64_C(6));
  static inline const uint64_t t7 = []() {
    List<uint64_t> l = e::e0().template choose<List<uint64_t>>(
        List<uint64_t>::cons(1, List<uint64_t>::cons(2, List<uint64_t>::nil())),
        List<uint64_t>::cons(3, List<uint64_t>::nil()));
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return UINT64_C(0);
    } else {
      const auto &[n, _] = std::get<List<uint64_t>::Cons>(l.v());
      return std::move(n);
    }
  }();
  static inline const uint64_t t8 = []() {
    auto &&_sv = e::e0().template choose<e>(e::f(7), e::e0());
    if (std::holds_alternative<e::E0>(_sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[n] = std::get<e::F>(_sv.v());
      return n;
    }
  }();
  static inline const uint64_t t9 = []() -> uint64_t {
    auto _cs = e::e0().template choose<std::optional<uint64_t>>(
        std::make_optional<uint64_t>(UINT64_C(7)), std::optional<uint64_t>());
    if (_cs.has_value()) {
      const uint64_t &n = *_cs;
      return n;
    } else {
      return 0;
    }
  }();
};
