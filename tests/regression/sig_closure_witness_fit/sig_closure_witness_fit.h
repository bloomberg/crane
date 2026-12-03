#pragma once
/// @file
/// Found by Ephyra round 28. With `Mapping.Shared`'s `sig` its witness, a `sig`
/// whose witness is a function returning a non-scalar
/// (`{f : bool -> list nat | True}`), built with `exist` from a lambda and
/// passed to a function. The typed-fit check found the lambda, a
/// `closure (bool) -> list nat`, put in the `sig<fn(bool) -> list nat>`
/// parameter (destination, unrelated). `result2`: a lambda whose result is such
/// a `sig`, as `hd_or`'s default, was refused the same way (argument,
/// unrelated, fn \<- closure). The C++ compiled and was right.
///
/// Fixed: the coercion machinery unfolded aliases and zero-argument mappings
/// but not a typed mapping whose C++ type is one of its components; it now
/// reads such a type as that component (`sig A P` is `A`, `Coerce.aliases_in`),
/// so the closure is compared with the witness's function type.
///
/// Expected: extracts under CRANE_CHECK_IR, `result = 31`, `result2 = 5`.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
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

struct ListDef {
  template <typename A> static List<A> repeat(const A &x, uint64_t n);
};

struct SigClosureWitnessFit {
  static uint64_t use(const crane::fn<List<uint64_t>(bool)> &w);
  static inline const uint64_t result = use([](bool b) -> List<uint64_t> {
    if (b) {
      return List<uint64_t>::of({1, 2, 3});
    } else {
      return List<uint64_t>::cons(4, List<uint64_t>::nil());
    }
  });

  /// The same as a function's result: a lambda returning a `sig` of a function,
  /// the default of `SigClosureWitnessFit::hd_or` (argument, unrelated, fn \<-
  /// closure).
  template <typename A> static A hd_or(A d, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return d;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  }

  static inline const uint64_t result2 = []() {
    return hd_or<crane::fn<crane::fn<List<uint64_t>(uint64_t)>(uint64_t)>>(
        [](uint64_t k) {
          return [=](uint64_t n) {
            return ListDef::repeat<uint64_t>(0, n + k);
          };
        },
        List<crane::fn<crane::fn<List<uint64_t>(uint64_t)>(uint64_t)>>::nil())(
        UINT64_C(2))(UINT64_C(3)).length();
  }();
};

template <typename A> List<A> ListDef::repeat(const A &x, uint64_t n) {
  if (n == 0) {
    return List<A>::nil();
  }
  uint64_t k = n - 1;
  return List<A>::cons(x, repeat<A>(x, k));
}
