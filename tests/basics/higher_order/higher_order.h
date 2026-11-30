#pragma once
/// @file
/// Test higher-order functions

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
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

    template <typename CraneU>
    list(const list<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename list<CraneU>::Nil>(_other.v())) {
              return Nil{};
            } else {
              const auto &[a0, a1] =
                  std::get<typename list<CraneU>::Cons>(_other.v());
              return Cons{
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const CraneU &>) {
                      return crane_convert<A>(a0);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  (a1 ? std::make_shared<list<A>>(crane_convert<list<A>>(*a1))
                      : nullptr)};
            }
          }()) {}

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

  template <typename T1, typename T2, typename F1>
  static T2 list_rect(T2 f, F1 &&f0, const list<T1> &l) {
    if (std::holds_alternative<typename list<T1>::Nil>(l.v())) {
      return f;
    } else {
      const auto &[a0, a1] = std::get<typename list<T1>::Cons>(l.v());
      return f0(a0, *a1, list_rect<T1, T2>(std::move(f), f0, *a1));
    }
  }

  template <typename T1, typename T2, typename F1>
  static T2 list_rec(T2 f, F1 &&f0, const list<T1> &l) {
    return list_rect<T1, T2>(std::move(f), f0, l);
  }

  /// `map f l` applies @p f to each element of @p l, producing a new list.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename T1, typename T2, typename F0>
    requires std::is_invocable_r_v<T2, F0 &, const T1 &>
  static list<T2> map(F0 &&f, const list<T1> &l) {
    if (std::holds_alternative<typename list<T1>::Nil>(l.v())) {
      return list<T2>::nil();
    } else {
      const auto &[a0, a1] = std::get<typename list<T1>::Cons>(l.v());
      return list<T2>::cons(f(a0), map<T1, T2>(f, *a1));
    }
  }

  /// `foldr f z l` folds @p l from the right using @p f with initial
  /// accumulator @p z.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename T1, typename T2, typename F0>
    requires std::is_invocable_r_v<T2, F0 &, const T1 &, T2>
  static T2 foldr(F0 &&f, T2 z, const list<T1> &l) {
    if (std::holds_alternative<typename list<T1>::Nil>(l.v())) {
      return z;
    } else {
      const auto &[a0, a1] = std::get<typename list<T1>::Cons>(l.v());
      return f(a0, foldr<T1, T2>(f, std::move(z), *a1));
    }
  }

  /// `foldl f z l` folds @p l from the left using @p f with initial
  /// accumulator @p z. This is tail-recursive.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename T1, typename T2, typename F0>
    requires std::is_invocable_r_v<T2, F0 &, T2 &&, const T1 &>
  static T2 foldl(F0 &&f, T2 z, const list<T1> &l) {
    if (std::holds_alternative<typename list<T1>::Nil>(l.v())) {
      return z;
    } else {
      const auto &[a0, a1] = std::get<typename list<T1>::Cons>(l.v());
      return foldl<T1, T2>(f, f(std::move(z), a0), *a1);
    }
  }

  /// `compose g f` returns the composition of @p g after @p f.
  ///
  /// @tparam F0 callable for parameter @p g
  /// @tparam F1 callable for parameter @p f
  template <typename T1, typename T2, typename T3, typename F0, typename F1>
    requires std::is_invocable_r_v<T3, F0 &, T2> &&
             std::is_invocable_r_v<T2, F1 &, const T1 &>
  static T3 compose(F0 &&g, F1 &&f, const T1 &x) {
    return g(f(x));
  }

  /// `iterate n f x` applies @p f to @p x a total of @p n times.
  template <typename T1, typename F1>
  static T1 iterate(uint64_t n, F1 &&f, T1 x) {
    if (n <= 0) {
      return x;
    }
    uint64_t m = n - 1;
    return f(iterate<T1>(m, f, std::move(x)));
  }

  /// `adder n` returns a function that adds `n` to its argument.
  static uint64_t adder(uint64_t x0_, uint64_t x1_);

  /// `twice f` returns a function that applies @p f two times.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1> &&
             std::is_invocable_r_v<T1, F0 &, const T1 &>
  static T1 twice(F0 &&f, const T1 &x) {
    return f(f(x));
  }

  /// `pipe x f` applies @p f to @p x, simulating a pipeline operator.
  ///
  /// @tparam F1 callable for parameter @p f
  template <typename T1, typename T2, typename F1>
    requires std::is_invocable_r_v<T2, F1 &, const T1 &>
  static T2 pipe(const T1 &x, F1 &&f) {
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
      UINT64_C(3),
      [](uint64_t _x0) -> uint64_t { return 2 + _x0; },
      UINT64_C(0));
  static inline const uint64_t test_adder = adder(UINT64_C(5), UINT64_C(3));
  static inline const uint64_t test_twice = twice<uint64_t>(
      [](uint64_t _x0) -> uint64_t { return 1 + _x0; },
      UINT64_C(5));
  static inline const uint64_t test_pipe = pipe<uint64_t, uint64_t>(
      UINT64_C(5),
      [](uint64_t _x0) -> uint64_t { return adder(UINT64_C(3), _x0); });
};
