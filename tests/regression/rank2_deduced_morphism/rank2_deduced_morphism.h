#pragma once
/// @file
/// Rank-2 parameters whose quantified variable C++ deduces. `h` takes a
/// `box X`, so a use `h nat b` is the call `h(b)`, with no type tag, and
/// `unbox` passed for it is a generic lambda over `X` deduced from its
/// argument. The same holds for a monad morphism between two generated types,
/// `option ~> list`: its first parameter, `option X`, names `X` as a template
/// argument.

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool_ { TRUE_, FALSE_ };

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in nat can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
struct Nat {
  // TYPES
  struct O {};

  struct S {
    std::shared_ptr<Nat> a0;
  };

  using variant_t = std::variant<O, S>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Nat() {}

  explicit Nat(O _v) : v_(_v) {}

  explicit Nat(S _v) : v_(std::move(_v)) {}

  static Nat o() { return Nat(O{}); }

  static Nat s(crane::shared_child_slot<Nat> a0) { return Nat(S{a0.take()}); }

  // MANIPULATORS
  ~Nat() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
      if (auto *_alt = std::get_if<S>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Nat> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Nat(const Nat &) = default;
  Nat &operator=(const Nat &) = default;
  Nat(Nat &&) = default;
  Nat &operator=(Nat &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// `option A` is the extension of `A` with an extra element `None`
template <typename A> struct Option {
  // TYPES
  struct Some {
    A a;
  };

  struct None {};

  using variant_t = std::variant<Some, None>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Option() {}

  explicit Option(Some _v) : v_(std::move(_v)) {}

  explicit Option(None _v) : v_(_v) {}

  static Option<A> some(A a) { return Option<A>(Some{std::move(a)}); }

  static Option<A> none() { return Option<A>(None{}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// `prod A B`, written `A * B`, is the product of `A` and `B`; the pair
/// `pair A B a b` of `a` and `b` is abbreviated `(a,b)`
template <typename A, typename B> struct Prod {
  // DATA
  A a0;
  B a1;

  // ACCESSORS
  Prod<A, B> clone() const { return {a0, a1}; }

  // CREATORS
  static Prod<A, B> pair(A a0, B a1) { return {std::move(a0), std::move(a1)}; }
};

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
};

struct Rank2DeducedMorphism {
  template <typename A> struct box {
    // DATA
    A a0;

    // ACCESSORS
    box<A> clone() const { return {a0}; }

    // CREATORS
    static box<A> box0(A a0) { return {std::move(a0)}; }
  };

  template <typename A, typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const A &>
  static P box_rect(F0 &&f, const box<A> &b) {
    const auto &[a] = b;
    return f(a);
  }

  template <typename A, typename P, typename F0>
  static P box_rec(F0 &&f, const box<A> &b) {
    return box_rect<A, P>(f, b);
  }

  template <typename X> static X unbox(const box<X> &b) {
    const auto &[x] = b;
    return x;
  }

  template <typename F0> static Prod<Nat, Bool_> both(F0 &&h) {
    return Prod<Nat, Bool_>::pair(
        h(box<Nat>::box0(Nat::s(Nat::s(Nat::s(Nat::o()))))),
        h(box<Bool_>::box0(Bool_::TRUE_)));
  }

  static inline const Prod<Nat, Bool_> test =
      both([]<typename X>(const box<X> &x) -> X { return unbox<X>(x); });

  template <typename X> static List<X> to_list(const Option<X> &o) {
    if (std::holds_alternative<typename Option<X>::Some>(o.v())) {
      const auto &[x] = std::get<typename Option<X>::Some>(o.v());
      return List<X>::cons(x, List<X>::nil());
    } else {
      return List<X>::nil();
    }
  }

  /// A monad morphism applied at two types.
  template <typename F0>
  static Prod<List<Nat>, List<Bool_>> morph_both(F0 &&m) {
    return Prod<List<Nat>, List<Bool_>>::pair(
        m(Option<Nat>::some(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))),
        m(Option<Bool_>::none()));
  }

  static inline const Prod<List<Nat>, List<Bool_>> morphed = morph_both(
      []<typename X>(const Option<X> &x) -> List<X> { return to_list<X>(x); });
};
