#pragma once
/// @file
/// Crane bug: a function argument whose type is quantified over a type and
/// mentions a family of it,
/// `f0 : forall A x (t : list A), P A t -> P A (x :: t)`, is adapted with the
/// wrong signature, and the program throws `std::bad_any_cast`. The argument is
/// erased to
/// <tt>crane_erase_fn\<crane::obj\>([](crane::obj, List\<crane::obj\>, uint64_t k) { \.\.\. })</tt>,
/// which unboxes its list parameter as a `List<crane::obj>`; `grect2` calls it
/// with a `List<uint64_t>`. A rank-2 argument without the family works.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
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

  template <typename U>
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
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
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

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
};

struct Rank2FamilyArgumentAdapter {
  template <typename P, typename A, typename F>
  static P grect2(const P &f, F &&f0, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return f;
    }
    const auto &[x, t] = std::get<typename List<A>::Cons>(l.v());
    return crane_any_cast<P>(f0(x, *t, grect2<P, A>(f, f0, *t)));
  }

  template <typename A> static uint64_t len2(const List<A> &l) {
    return grect2<uint64_t, A>(
        []() { return UINT64_C(0); }(),
        [](const auto &, const auto &, uint64_t k) { return k + 1; },
        l);
  }

  static inline const uint64_t result =
      len2<uint64_t>(List<uint64_t>::of({1, 2, 3}));
};
