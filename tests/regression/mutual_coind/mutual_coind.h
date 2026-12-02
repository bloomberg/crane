#pragma once
/// @file

#include "crane_fn.h"
#include "lazy.h"
#include <atomic>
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
};

struct MutualCoind {
  template <typename A> struct streamA;
  template <typename A> struct streamB;

  template <typename A> struct streamA {
    // TYPES
    template <typename CraneS0 = streamA<A>, typename CraneS1 = streamB<A>>
    struct ConsA_ {
      A a0;
      CraneS1 a1;
    };

    using ConsA = ConsA_<>;
    using variant_t = std::variant<ConsA>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    streamA() {}

    explicit streamA(ConsA _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit streamA(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static streamA<A> consa(A a0, streamB<A> a1) {
      return streamA<A>(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, std::move(a0), std::move(a1)));
    }

    explicit streamA(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {
    }

    template <typename F> static streamA<A> lazy_(F &&thunk) {
      return streamA<A>(
          crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  template <typename A> struct streamB {
    // TYPES
    template <typename CraneS0 = streamB<A>, typename CraneS1 = streamA<A>>
    struct ConsB_ {
      A a0;
      CraneS1 a1;
    };

    using ConsB = ConsB_<>;
    using variant_t = std::variant<ConsB>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    streamB() {}

    explicit streamB(ConsB _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit streamB(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static streamB<A> consb(A a0, streamA<A> a1) {
      return streamB<A>(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, std::move(a0), std::move(a1)));
    }

    explicit streamB(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {
    }

    template <typename F> static streamB<A> lazy_(F &&thunk) {
      return streamB<A>(
          crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  template <typename A> static A headA(const streamA<A> &s) {
    const auto &[x, _] = std::get<typename streamA<A>::ConsA>(s.v());
    return x;
  }

  template <typename A> static streamB<A> tailA(const streamA<A> &s) {
    const auto &[_, t] = std::get<typename streamA<A>::ConsA>(s.v());
    return t;
  }

  template <typename A> static A headB(const streamB<A> &s) {
    const auto &[x, _] = std::get<typename streamB<A>::ConsB>(s.v());
    return x;
  }

  template <typename A> static streamA<A> tailB(const streamB<A> &s) {
    const auto &[_, t] = std::get<typename streamB<A>::ConsB>(s.v());
    return t;
  }

  static streamA<uint64_t> countA(uint64_t n);
  static streamB<uint64_t> countB(uint64_t n);

  template <typename A>
  static List<A> takeA(uint64_t fuel, const streamA<A> &s) {
    if (fuel == 0) {
      return List<A>::nil();
    }
    uint64_t f = fuel - 1;
    const auto &[x, t] = std::get<typename streamA<A>::ConsA>(s.v());
    return List<A>::cons(x, takeB<A>(f, t));
  }

  template <typename A>
  static List<A> takeB(uint64_t fuel, const streamB<A> &s) {
    if (fuel == 0) {
      return List<A>::nil();
    }
    uint64_t f = fuel - 1;
    const auto &[x, t] = std::get<typename streamB<A>::ConsB>(s.v());
    return List<A>::cons(x, takeA<A>(f, t));
  }

  static inline const uint64_t test_headA = headA<uint64_t>(countA(0));
  static inline const uint64_t test_headB = headB<uint64_t>(countB(10));
  static inline const List<uint64_t> test_take5 = takeA<uint64_t>(5, countA(0));
};
