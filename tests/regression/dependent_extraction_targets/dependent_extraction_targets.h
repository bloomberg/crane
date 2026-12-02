#pragma once
/// @file
/// Crane bug: two `Crane Extraction` targets in one file, the later depending
/// on the earlier, give a later header that does not compile even on its own:
/// it includes the earlier header and then defines the enclosing struct, which
/// that header already did -- "redefinition of 'DependentExtractionTargets'".
/// The same for a submodule and its parent, for sibling modules `A` and `B`
/// with `B` using `A`, and for a section's definition and then its module.
/// `regression/cross_unit_duplicate_symbol` covers two files.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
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

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }
};

struct DependentExtractionTargets {
  struct Inner {
    struct t {
      // TYPES
      struct A {};

      struct B {
        uint64_t a0;
      };

      using variant_t = std::variant<A, B>;

    private:
      // DATA
      variant_t v_;

    public:
      // CREATORS
      t() {}

      explicit t(A _v) : v_(_v) {}

      explicit t(B _v) : v_(std::move(_v)) {}

      static t a() { return t(A{}); }

      static t b(uint64_t a0) { return t(B{a0}); }

      // MANIPULATORS
      inline variant_t &v_mut() { return v_; }

      // ACCESSORS
      const variant_t &v() const { return v_; }
    };

    template <typename P, typename F1>
      requires std::is_invocable_r_v<P, F1 &, const uint64_t &>
    static P t_rect(P f0, F1 &&f1, const t &t0) {
      if (std::holds_alternative<t::A>(t0.v())) {
        return f0;
      } else {
        const auto &[n] = std::get<t::B>(t0.v());
        return f1(n);
      }
    }

    template <typename P, typename F1>
    static P t_rec(P f0, F1 &&f1, const t &t0) {
      return t_rect<P>(std::move(f0), f1, t0);
    }

    static uint64_t f(const t &x);

    struct Deep {
      static inline const uint64_t g = f(t::b(UINT64_C(4)));
    };
  };

  struct A {
    struct t {
      // DATA
      uint64_t a0;

      // ACCESSORS
      t clone() const { return {a0}; }

      // CREATORS
      static t t0(uint64_t a0) { return {a0}; }
    };

    template <typename P, typename F0>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    static P t_rect(F0 &&f0, const t &t0) {
      const auto &[n] = t0;
      return f0(n);
    }

    template <typename P, typename F0> static P t_rec(F0 &&f0, const t &t0) {
      return t_rect<P>(f0, t0);
    }

    static uint64_t get(const t &x);
  };

  struct B {
    static inline const uint64_t use = A::get(A::t::t0(UINT64_C(9)));
  };

  template <typename X> static List<X> rep(const X &z, uint64_t n) {
    if (n == 0) {
      return List<X>::nil();
    }
    uint64_t m = n - 1;
    return List<X>::cons(z, rep<X>(z, m));
  }

  static inline const uint64_t result =
      Inner::Deep::g + B::use + rep<uint64_t>(UINT64_C(7), 3).length();
};
