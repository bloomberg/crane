#pragma once
/// @file
/// Under `Mapping.NatGMP`, a constant whose value is arithmetic on an inlined
/// local fix is initialised by a lambda, which captures nothing, around the
/// initialiser. It had no declared return type: static inline const mpz_class a
/// = []() { return `&`() { ...; return go(...); }() * (3_mpz); }(); so it
/// returned GMP's product expression template, which refers to the temporaries
/// `go(...)` and `3_mpz`, destroyed when it returns: `a` printed empty and `b`
/// came out 2 instead of 14. Where the initialiser may be a proxy of a value,
/// the lambda is now declared at the variable's type, `[]() -> mpz_class`. The
/// constant-initialiser sibling of `lambda_returns_expression_template_gmp`.
/// Found by cranefuzz (round 47, FZ_GMP mode, seeds 47001-47004).

#include "crane_fn.h"
#include <atomic>
#include <gmpxx.h>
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

struct ConstantInitLambdaExpressionTemplateGmp {
  static inline const mpz_class a = []() -> mpz_class {
    return [&]() {
      auto go = [&](const List<bool> &l) -> mpz_class {
        const List<bool> *cur_l = &l;
        while (const auto *c = std::get_if<List<bool>::Cons>(&cur_l->v())) {
          const auto &[_, r] = *c;
          cur_l = r.get();
        }
        return (7_mpz);
      };
      return go(List<bool>::nil());
    }() * (3_mpz);
  }();
  static inline const mpz_class b = []() -> mpz_class {
    return [&]() {
      auto go = [&](const List<bool> &l) -> mpz_class {
        const List<bool> *cur_l = &l;
        while (const auto *c = std::get_if<List<bool>::Cons>(&cur_l->v())) {
          const auto &[_, r] = *c;
          cur_l = r.get();
        }
        return (7_mpz);
      };
      return go(List<bool>::nil());
    }() + [&]() {
      auto go = [&](const List<bool> &l) -> mpz_class {
        const List<bool> *cur_l = &l;
        while (const auto *c = std::get_if<List<bool>::Cons>(&cur_l->v())) {
          const auto &[_, r] = *c;
          cur_l = r.get();
        }
        return (7_mpz);
      };
      return go(List<bool>::cons(true, List<bool>::nil()));
    }();
  }();
};
