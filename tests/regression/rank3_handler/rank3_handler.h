#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <utility>
#include <variant>

/// `bool_` is the datatype of the boolean values `true` and `false`.
enum class Bool_ { TRUE_, FALSE_ };

/// `nat` is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in `nat` can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`.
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

/// `option A` is the extension of `A` with an extra element `None`.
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

/// Polymorphism of rank three: a handler polymorphic in its own type argument,
/// a consumer that applies such a handler at two different types, and a
/// function that hands a handler to such a consumer.
///
/// Each rank-2 argument is extracted as a polymorphic function object -- a
/// lambda with its own `template <typename>` -- because no single instantiation
/// would do: `useTwice` applies the same handler at `nat` and at `bool`.
template <typename X> struct ReqA {
  // DATA
  X a0;

  // ACCESSORS
  ReqA<X> clone() const { return {a0}; }

  // CREATORS
  static ReqA<X> mka(X a0) { return {std::move(a0)}; }
};

/// Rank 2: applies its handler at two types, so a monomorphic argument could
/// not stand in for it.
template <typename F> Option<Nat> useTwice(F &&f) {
  auto &&_sv = f(ReqA<Nat>::mka(
      Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))))));
  if (std::holds_alternative<Option<Nat>::None>(_sv.v())) {
    return Option<Nat>::none();
  } else {
    const auto &[n] = std::get<Option<Nat>::Some>(_sv.v());
    auto &&_sv0 = f(ReqA<Bool_>::mka(Bool_::TRUE_));
    if (std::holds_alternative<Option<Bool_>::None>(_sv0.v())) {
      return Option<Nat>::none();
    } else {
      const auto &[b] = std::get<Option<Bool_>::Some>(_sv0.v());
      switch (b) {
      case Bool_::TRUE_: {
        return Option<Nat>::some(n);
      }
      case Bool_::FALSE_: {
        return Option<Nat>::none();
      }
      default:
        std::unreachable();
      }
    }
  }
}

/// Rank 3: its own argument takes a handler.
template <typename F> Option<Nat> runWith(F &&k) {
  return k([]<typename X>(const ReqA<X> &a) -> Option<X> {
    const auto &[x] = a;
    return Option<X>::some(x);
  });
}

/// The same rank-3 shape at another result type: the handler `runWith2`
/// supplies is the same polymorphic function object, and only the consumer's
/// result differs.
template <typename F> Option<Bool_> runWith2(F &&k) {
  return k([]<typename X>(const ReqA<X> &a) -> Option<X> {
    const auto &[x] = a;
    return Option<X>::some(x);
  });
}

const Option<Nat> top = runWith([](auto &&_ec0) { return useTwice(_ec0); });
