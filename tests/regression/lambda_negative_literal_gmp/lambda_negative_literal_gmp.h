#pragma once
/// @file
/// Under `Mapping.ZGMP`, a lambda whose body is a negative `Z` literal was
/// `[](const mpz_class &) { return (-19_mpz); }`, with no declared return type.
/// `-19_mpz` is GMP's negation expression template over the temporary `19_mpz`,
/// destroyed when the lambda returns, so the value read through the `crane::fn`
/// was garbage (`t` came out 6133608272 instead of 19); a lambda returning
/// `0_mpz` on one path and `(-1_mpz)` on another did not compile ("return type
/// must match previous return type"). A negative numeral of a mapped type whose
/// copies duplicate the value now counts as a proxy of it, so such a lambda is
/// declared at the value's type, `-> mpz_class`, also where the body's Core
/// type is not known. The negative-literal sibling of
/// `lambda_returns_expression_template_gmp`. Found by cranefuzz (round 46,
/// FZ_GMP mode, seeds 46001-46003).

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

struct LambdaNegativeLiteralGmp {
  static inline const mpz_class t = []() -> mpz_class {
    crane::fn<mpz_class(mpz_class)> w0 =
        [](const mpz_class &) -> mpz_class { return (-19_mpz); };
    mpz_class abs1 = abs(w0((0_mpz)));
    return abs1 < 0 ? mpz_class(0) : mpz_class(abs1);
  }();
  static inline const mpz_class u = []() -> mpz_class {
    crane::fn<mpz_class(mpz_class)> w0 =
        [](const mpz_class &) -> mpz_class { return (-19_mpz); };
    mpz_class abs1 = abs(w0((1_mpz)));
    mpz_class abs2 = abs(w0((0_mpz)));
    return (abs2 < 0 ? mpz_class(0) : mpz_class(abs2)) +
           (abs1 < 0 ? mpz_class(0) : mpz_class(abs1));
  }();
  static inline const mpz_class w = []() -> mpz_class {
    List<mpz_class> l = List<mpz_class>::cons(
        (1_mpz), List<mpz_class>::cons((2_mpz), List<mpz_class>::nil()));
    if (std::holds_alternative<List<mpz_class>::Nil>(l.v())) {
      return (0_mpz);
    } else {
      const auto &[_, l0] = std::get<List<mpz_class>::Cons>(l.v());
      if (std::holds_alternative<List<mpz_class>::Nil>(l0->v())) {
        return (0_mpz);
      } else {
        return (-1_mpz);
      }
    }
  }();
};
