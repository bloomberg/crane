#pragma once
/// @file
/// Crane bug, found by Ephyra round 31: a polymorphic helper at a function type
/// handed to `id` (declared at `crane::obj`). Type reconstruction instantiates
/// `nth_or`'s `A` at the erased type, so the list elements are coerced into a
/// box and lowered as erased callables (`crane_erase_fn` of a generic lambda
/// returning `List<crane::obj>`), while the call names
/// `nth_or<crane::fn<List<uint64_t>(uint64_t)>>`: "no viable conversion from
/// 'fn\<crane::obj (...)\>' to 'fn\<List\<unsigned long long\> (unsigned long
/// long)\>'". Expected: `c = 1`. Present at 081553f85.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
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

struct Datatypes {
  template <typename A> static A id(A x);
};

struct ListDef {
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct IdPolyHelperElementsErased {
  template <typename A> static A nth_or(const List<A> &l, uint64_t n, A d) {
    return ListDef::nth<A>(n, l, std::move(d));
  }

  static inline const uint64_t c =
      Datatypes::id<crane::fn<List<uint64_t>(uint64_t)>>(
          nth_or<crane::fn<List<uint64_t>(uint64_t)>>(
              List<crane::fn<List<uint64_t>(uint64_t)>>::cons(
                  [](uint64_t) {
                    return List<uint64_t>::cons(7, List<uint64_t>::nil());
                  },
                  List<crane::fn<List<uint64_t>(uint64_t)>>::nil()),
              0,
              [](uint64_t) { return List<uint64_t>::nil(); }))(UINT64_C(0))
          .length();
};

template <typename A> A Datatypes::id(A x) { return x; }

template <typename A> A ListDef::nth(uint64_t n, const List<A> &l, A default_) {
  if (n == 0) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    }
    const auto &[_, l_] = std::get<typename List<A>::Cons>(l.v());
    return nth<A>(m, *l_, std::move(default_));
  }
}
