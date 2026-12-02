#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// `fin n` is a way to represent \\<tt>1 \.\. n\\</tt>
///
/// `fin n` can be seen as a n-uplet of unit. `F1` is the first element of the
/// n-uplet. If `f` is the k-th element of the (n-1)-uplet, `FS f` is the
/// (k+1)-th element of the n-uplet.
///
/// Author: Pierre Boutillier Institution: PPS, INRIA 12/2010-01/2012-07/2012
struct T {
  // TYPES
  struct F1 {
    uint64_t n;
  };

  struct FS {
    uint64_t n;
    std::shared_ptr<T> a1;
  };

  using variant_t = std::variant<F1, FS>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  T() {}

  explicit T(F1 _v) : v_(std::move(_v)) {}

  explicit T(FS _v) : v_(std::move(_v)) {}

  static T f1(uint64_t n) { return T(F1{n}); }

  static T fs(uint64_t n, crane::shared_child_slot<T> a1) {
    return T(FS{n, a1.take()});
  }

  // MANIPULATORS
  ~T() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<T> {
      if (auto *_alt = std::get_if<FS>(&_v)) {
        if (_alt->a1 && _alt->a1.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a1);
        }
      }
      return nullptr;
    };
    std::shared_ptr<T> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  T(const T &) = default;
  T &operator=(const T &) = default;
  T(T &&) = default;
  T &operator=(T &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

template <typename A> struct T0 {
  // TYPES
  struct Nil {};

  struct Cons {
    A h;
    uint64_t n;
    std::shared_ptr<T0<A>> a2;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  T0() {}

  explicit T0(Nil _v) : v_(_v) {}

  explicit T0(Cons _v) : v_(std::move(_v)) {}

  static T0<A> nil() { return T0<A>(Nil{}); }

  static T0<A> cons(A h, uint64_t n, T0<A> a2) {
    return T0<A>(Cons{std::move(h), n, std::make_shared<T0<A>>(std::move(a2))});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Vector {
  template <typename A> static A nth(uint64_t _x, const T0<A> &v0, const T &p);
  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, B &&, const A &>
  static B fold_left(F0 &&f, B b, uint64_t _x, const T0<A> &v0);
};

/// `Vector.nth` eliminates the vector under a motive `Fin.t n -> A` and then
/// applies the result to the index. The generated match keeps the motive's
/// arrow as the lambda's declared return type, `std::function<T1(T)>`, while
/// each branch returns a `T1` -- so the extra argument is consumed twice in the
/// type and once in the term.
struct DependentVectorNth {
  static inline const T0<uint64_t> v = T0<uint64_t>::cons(
      UINT64_C(1), UINT64_C(2),
      T0<uint64_t>::cons(
          UINT64_C(2), UINT64_C(1),
          T0<uint64_t>::cons(UINT64_C(3), UINT64_C(0), T0<uint64_t>::nil())));
  static inline const uint64_t run =
      Vector::nth<uint64_t>(3, v, T::fs(UINT64_C(2), T::f1(UINT64_C(1)))) +
      Vector::fold_left<uint64_t, uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          UINT64_C(0),
          3,
          v);
};

template <typename A> A Vector::nth(uint64_t, const T0<A> &v0, const T &p) {
  if (std::holds_alternative<typename T0<A>::Nil>(v0.v())) {
    throw std::logic_error("absurd case");
  } else {
    const auto &[x, _, v_] = std::get<typename T0<A>::Cons>(v0.v());
    if (std::holds_alternative<T::F1>(p.v())) {
      return x;
    } else {
      const auto &[n0, p_] = std::get<T::FS>(p.v());
      return nth<A>(std::sub_sat<uint64_t>(n0 + 1, UINT64_C(1)), *v_, *p_);
    }
  }
}

template <typename A, typename B, typename F0>
  requires std::is_invocable_r_v<B, F0 &, B &&, const A &>
B Vector::fold_left(F0 &&f, B b, uint64_t, const T0<A> &v0) {
  if (std::holds_alternative<typename T0<A>::Nil>(v0.v())) {
    return b;
  } else {
    const auto &[a, n0, w] = std::get<typename T0<A>::Cons>(v0.v());
    return fold_left<A, B>(f, f(std::move(b), a), n0, *w);
  }
}
