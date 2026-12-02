#pragma once
/// @file
/// Test higher-order functions

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct HigherOrder {
  /// A simple polymorphic list type.
  template <typename A> struct list {
    // TYPES
    struct Nil {};

    struct Cons {
      A a0;
      std::shared_ptr<list<A>> a1;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    list() {}

    explicit list(Nil _v) : v_(_v) {}

    explicit list(Cons _v) : v_(std::move(_v)) {}

    static list<A> nil() { return list<A>(Nil{}); }

    static list<A> cons(A a0, crane::shared_child_slot<list<A>> a1) {
      return list<A>(Cons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<list<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<list<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    list(const list &) = default;
    list &operator=(const list &) = default;
    list(list &&) = default;
    list &operator=(list &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F1>
  static P list_rect(P f, F1 &&f0, const list<A> &l) {
    if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
      return f;
    } else {
      const auto &[y, l0] = std::get<typename list<A>::Cons>(l.v());
      return f0(y, *l0, list_rect<A, P>(std::move(f), f0, *l0));
    }
  }

  template <typename A, typename P, typename F1>
  static P list_rec(P f, F1 &&f0, const list<A> &l) {
    return list_rect<A, P>(std::move(f), f0, l);
  }

  /// `map f l` applies @p f to each element of @p l, producing a new list.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, const A &>
  static list<B> map(F0 &&f, const list<A> &l) {
    if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
      return list<B>::nil();
    } else {
      const auto &[x, xs] = std::get<typename list<A>::Cons>(l.v());
      return list<B>::cons(f(x), map<A, B>(f, *xs));
    }
  }

  /// `foldr f z l` folds @p l from the right using @p f with initial
  /// accumulator @p z.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, const A &, B>
  static B foldr(F0 &&f, B z, const list<A> &l) {
    if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
      return z;
    } else {
      const auto &[x, xs] = std::get<typename list<A>::Cons>(l.v());
      return f(x, foldr<A, B>(f, std::move(z), *xs));
    }
  }

  /// `foldl f z l` folds @p l from the left using @p f with initial accumulator
  /// @p z. This is tail-recursive.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, B &&, const A &>
  static B foldl(F0 &&f, B z, const list<A> &l) {
    if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
      return z;
    } else {
      const auto &[x, xs] = std::get<typename list<A>::Cons>(l.v());
      return foldl<A, B>(f, f(std::move(z), x), *xs);
    }
  }

  /// `compose g f` returns the composition of @p g after @p f.
  ///
  /// @tparam F0 callable for parameter @p g
  /// @tparam F1 callable for parameter @p f
  template <typename A, typename B, typename C, typename F0, typename F1>
    requires std::is_invocable_r_v<C, F0 &, B> &&
             std::is_invocable_r_v<B, F1 &, const A &>
  static C compose(F0 &&g, F1 &&f, const A &x) {
    return g(f(x));
  }

  /// `iterate n f x` applies @p f to @p x a total of @p n times.
  template <typename A, typename F1> static A iterate(uint64_t n, F1 &&f, A x) {
    if (n == 0) {
      return x;
    }
    uint64_t m = n - 1;
    return f(iterate<A>(m, f, std::move(x)));
  }

  /// `adder n` returns a function that adds @p n to its argument.
  static uint64_t adder(uint64_t n, uint64_t m);

  /// `twice f` returns a function that applies @p f two times.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, A> &&
             std::is_invocable_r_v<A, F0 &, const A &>
  static A twice(F0 &&f, const A &x) {
    return f(f(x));
  }

  /// `pipe x f` applies @p f to @p x, simulating a pipeline operator.
  ///
  /// @tparam F1 callable for parameter @p f
  template <typename A, typename B, typename F1>
    requires std::is_invocable_r_v<B, F1 &, const A &>
  static B pipe(const A &x, F1 &&f) {
    return f(x);
  }

  static inline const list<uint64_t> test_list = list<uint64_t>::cons(
      UINT64_C(1),
      list<uint64_t>::cons(
          UINT64_C(2),
          list<uint64_t>::cons(
              UINT64_C(3),
              list<uint64_t>::cons(
                  UINT64_C(4),
                  list<uint64_t>::cons(UINT64_C(5), list<uint64_t>::nil())))));
  static inline const uint64_t test_map = foldr<uint64_t, uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      UINT64_C(0),
      map<uint64_t, uint64_t>(
          [](uint64_t _x0) -> uint64_t { return 1 + _x0; },
          test_list));
  static inline const uint64_t test_foldr = foldr<uint64_t, uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      UINT64_C(0),
      test_list);
  static inline const uint64_t test_foldl = foldl<uint64_t, uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      UINT64_C(0),
      test_list);
  static inline const uint64_t test_compose =
      compose<uint64_t, uint64_t, uint64_t>(
          [](uint64_t _x0) -> uint64_t { return 2 * _x0; },
          [](uint64_t _x0) -> uint64_t { return 1 + _x0; },
          UINT64_C(3));
  static inline const uint64_t test_iterate = iterate<uint64_t>(
      3,
      [](uint64_t _x0) -> uint64_t { return 2 + _x0; },
      UINT64_C(0));
  static inline const uint64_t test_adder = adder(5, 3);
  static inline const uint64_t test_twice = twice<uint64_t>(
      [](uint64_t _x0) -> uint64_t { return 1 + _x0; },
      UINT64_C(5));
  static inline const uint64_t test_pipe = pipe<uint64_t, uint64_t>(
      UINT64_C(5), [](uint64_t _x0) -> uint64_t { return adder(3, _x0); });
};
