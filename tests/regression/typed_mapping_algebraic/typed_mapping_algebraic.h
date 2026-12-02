#pragma once
/// @file
/// Typed mappings with an algebraic interface drive extraction: the mapped type
/// is the structured canonical type, a constructor is its build template, and a
/// match is the constructor views' case tests and projections.
///
/// - Suit: a three-constructor enumeration mapped to `std::uint8_t`.
/// - `Maybe A`: an option-like type mapped to
/// `std::optional<%stored(element)>`, whose component `element` is the field of
/// `Just`, so its stored type is the one Crane chooses for `A`.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }
};

struct TypedMappingAlgebraic {
  static uint64_t suit_code(std::uint8_t s);
  static std::uint8_t next_suit(std::uint8_t s);
  static std::optional<std::uint8_t> suit_of_code(uint64_t n);

  template <typename A> static A maybe_default(const std::optional<A> &m, A d) {
    if (!m.has_value()) {
      return d;
    }
    const A &x = *m;
    return x;
  }

  template <typename A, typename B, typename F0>
  static std::optional<B> maybe_map(F0 &&f, const std::optional<A> &m) {
    if (!m.has_value()) {
      return std::optional<B>{};
    }
    const A &x = *m;
    return std::optional<B>{f(x)};
  }

  static uint64_t code_after(uint64_t n);
  static uint64_t lengths(const List<std::optional<uint64_t>> &l);
};
