#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <stdexcept>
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

  template <typename U>
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }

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

/// A record with a `Type` field erases its dependent fields to `std::any`, so
/// `pairs` is declared
/// `List<pair<std::any, std::function<uint64_t(std::any)>>>`. The producers are
/// not erased to match: each element is built as a
/// `pair<uint64_t, <concrete lambda>>`, which does not convert, and the lambda
/// body adds to a `std::any` besides.
struct ErasedTypeFieldLambda {
  struct slot {
    List<std::pair<crane::obj, crane::fn<uint64_t(crane::obj)>>> pairs;
  };

  using sty = crane::obj;
  static uint64_t weigh(const slot &s);
  static inline const List<slot> slots = List<slot>::cons(
      slot{List<std::pair<crane::obj, crane::fn<uint64_t(crane::obj)>>>::cons(
          std::make_pair(
              UINT64_C(1),
              crane_erase_fn<uint64_t>(
                  [](const auto &x) { return crane::any_cast<uint64_t>(x); })),
          List<std::pair<crane::obj, crane::fn<uint64_t(crane::obj)>>>::cons(
              std::make_pair(
                  UINT64_C(2), crane_erase_fn<uint64_t>([](const auto &x) {
                    return crane::any_cast<uint64_t>(x) * UINT64_C(10);
                  })),
              List<std::pair<crane::obj,
                             crane::fn<uint64_t(crane::obj)>>>::nil()))},
      List<slot>::cons(
          slot{List<std::pair<crane::obj,
                              crane::fn<uint64_t(crane::obj)>>>::cons(
              std::make_pair(
                  List<uint64_t>::of({1, 2, 3}),
                  crane_erase_fn<uint64_t>(
                      [](const List<uint64_t> &_x) { return _x.length(); })),
              List<std::pair<crane::obj,
                             crane::fn<uint64_t(crane::obj)>>>::nil())},
          List<slot>::nil()));
  static inline const uint64_t run = slots.template fold_left<uint64_t>(
      [](uint64_t a, const slot &s) { return a + weigh(s); },
      UINT64_C(0));
};
