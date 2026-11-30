#pragma once
/// @file
/// A module type whose name contains a prime.  The name is used verbatim as a
/// C++ concept identifier:
///
/// {v
/// concept OrderedType' = requires { ... }
/// missing terminating ' character
/// v}

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <utility>
#include <variant>

enum class Bool0;
struct Nat;
/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool0 { TRUE_, FALSE_ };

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O.
/// Numbers in nat can be denoted using a decimal notation;
/// e.g. `3%nat` abbreviates `S (S (S O))`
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

  Bool0 eqb(const Nat &m) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const Nat *_loop_self = this;
    const Nat *_loop_m = &m;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return Bool0::TRUE_;
        } else {
          return Bool0::FALSE_;
        }
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return Bool0::FALSE_;
        } else {
          const auto &[a00] = std::get<typename Nat::S>(_loop_m->v());
          _loop_self = crane_raw(a0);
          _loop_m = crane_raw(a00);
        }
      }
    }
  }
};

template <typename M>
concept Ord_ = requires {
  typename M::t;
  {
    M::cmp(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<Bool0>;
};

struct ConceptNameWithPrime {
  struct NatOrd_ {
    using t = Nat;
    static Bool0 cmp(const Nat &x0_, const Nat &x1_);
  };

  template <Ord_ O> struct Use {
    static Bool0 same(typename O::t x0_, typename O::t x1_) {
      return O::cmp(std::move(x0_), std::move(x1_));
    }
  };

  using U = Use<NatOrd_>;
  static inline const Bool0 test = U::same(Nat::s(Nat::o()), Nat::s(Nat::o()));
};
