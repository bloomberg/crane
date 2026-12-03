#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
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
};

template <typename M>
concept HasElements = requires {
  typename M::t;
  requires (requires {
    {
      M::elements
    }
    -> std::convertible_to<List<typename M::t>>;
  } || requires {
    {
      M::elements()
    }
    -> std::convertible_to<List<typename M::t>>;
  });
  { M::head_or(std::declval<typename M::t>()) } -> std::same_as<typename M::t>;
};

struct ConceptQualifyArgs {
  template <HasElements E> struct UseElements {
    static typename E::t first_or_default(typename E::t x) {
      return E::head_or(std::move(x));
    }
  };

  struct NatElems {
    using t = uint64_t;
    [[gnu::used]] static inline const List<uint64_t> elements =
        List<uint64_t>::of({1, 2, 3});
    static uint64_t head_or(uint64_t d);
  };

  using UseNatElems = UseElements<NatElems>;
  static inline const uint64_t test =
      UseNatElems::first_or_default(UINT64_C(0));
};
