#pragma once
/// @file
/// Crane bug: a module type that mentions a record declared in the same
/// extracted module produces a concept and a struct that need each other. The
/// concept `T` mentions the module's own `ops`, so it is emitted after the
/// module's struct, but the functor `Use`, a member template of that struct, is
/// declared as `template <T X> struct Use` and needs the concept first:
/// "unknown type name 'T'".

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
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
};

struct ModuleTypeMentionsOuterRecord {
  template <typename A> struct ops {
    crane::fn<A(A, A)> plus;
    A zero;
  };

  struct NatT {
    using t = uint64_t;
    static inline const ops<uint64_t> o = ops<uint64_t>{
        [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
        0};
  };

  template <typename X> struct Use {
    static typename X::t sum(const List<typename X::t> &l) {
      return l.template fold_left<typename X::t>(X::o.plus, X::o.zero);
    }
  };

  using U = Use<NatT>;
  static inline const uint64_t result = U::sum(List<uint64_t>::of({1, 2, 3}));
};

template <typename M>
concept T = requires {
  typename M::t;
  requires (requires {
    {
      M::o
    }
    -> std::convertible_to<ModuleTypeMentionsOuterRecord::ops<typename M::t>>;
  } || requires {
    {
      M::o()
    }
    -> std::convertible_to<ModuleTypeMentionsOuterRecord::ops<typename M::t>>;
  });
};
