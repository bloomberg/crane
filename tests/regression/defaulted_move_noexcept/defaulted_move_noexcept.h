#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <utility>
#include <variant>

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

struct DefaultedMoveNoexcept {
  /// A recursive datatype gets a user-declared destructor, and so re-defaulted
  /// moves. Their exception specification is inferred: `noexcept` exactly when
  /// moving the payload is.
  template <typename A> struct seq {
    // TYPES
    struct Nil {};

    struct Cons {
      A a;
      std::shared_ptr<seq<A>> s;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    seq() {}

    explicit seq(Nil _v) : v_(_v) {}

    explicit seq(Cons _v) : v_(std::move(_v)) {}

    static seq<A> nil() { return seq<A>(Nil{}); }

    static seq<A> cons(A a, crane::shared_child_slot<seq<A>> s) {
      return seq<A>(Cons{std::move(a), s.take()});
    }

    // MANIPULATORS
    ~seq() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<seq<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->s && _alt->s.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->s);
          }
        }
        return nullptr;
      };
      std::shared_ptr<seq<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    seq(const seq &) = default;
    seq &operator=(const seq &) = default;
    seq(seq &&) = default;
    seq &operator=(seq &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F1>
  static P seq_rect(P f, F1 &&f0, const seq<A> &s) {
    if (std::holds_alternative<typename seq<A>::Nil>(s.v())) {
      return f;
    } else {
      const auto &[a, s0] = std::get<typename seq<A>::Cons>(s.v());
      return f0(a, *s0, seq_rect<A, P>(std::move(f), f0, *s0));
    }
  }

  template <typename A, typename P, typename F1>
  static P seq_rec(P f, F1 &&f0, const seq<A> &s) {
    return seq_rect<A, P>(std::move(f), f0, s);
  }

  template <typename A> static Nat len(const seq<A> &s) {
    if (std::holds_alternative<typename seq<A>::Nil>(s.v())) {
      return Nat::o();
    } else {
      const auto &[_, r] = std::get<typename seq<A>::Cons>(s.v());
      return Nat::s(len<A>(*r));
    }
  }
};
