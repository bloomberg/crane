#pragma once
/// @file
/// Crane bug: a function of three arguments passed where a type variable stands
/// for its type -- `wrap add3`, `idp add3` -- is curried only one level. The
/// slot is `crane::fn<fn<fn<uint64_t(uint64_t)>(uint64_t)>(uint64_t)>`, and the
/// generated adapter is
/// <tt>[](uint64_t _ec0) { return [=](uint64_t _ec1, uint64_t _ec2) { \.\.\. }; }</tt>:
/// its inner lambda still takes two arguments, and `crane::fn`'s curried call
/// path invokes it with one -- "no matching function for call to 'invoke'" in
/// `fn.h`. Two arguments are curried correctly.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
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

struct ThreeArgumentCurriedSlot {
  template <typename A> static A idp(A x) { return x; }

  static uint64_t add3(uint64_t a, uint64_t b, uint64_t c);
  static uint64_t f3(uint64_t x, uint64_t x0, uint64_t x1);

  template <typename A> static List<A> wrap(const A &x) {
    return List<A>::cons(x, List<A>::nil());
  }

  static inline const List<crane::fn<uint64_t(uint64_t, uint64_t,
                                              uint64_t)>> ws =
      wrap<crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)>>(add3);
  static inline const uint64_t result = f3(1, 2, 3) + []() {
    auto &&_sv = ws;
    if (std::holds_alternative<
            List<crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)>>::Nil>(
            _sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[g, _] = std::get<
          List<crane::fn<uint64_t(uint64_t, uint64_t, uint64_t)>>::Cons>(
          _sv.v());
      return g(UINT64_C(1), UINT64_C(1), UINT64_C(1));
    }
  }();
};
