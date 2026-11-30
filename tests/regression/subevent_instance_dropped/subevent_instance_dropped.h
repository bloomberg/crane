#pragma once
/// @file
/// Crane bug: a function that takes an ITree subevent instance (`E -< X`)
/// loses the instance -- and every other parameter's name -- from its
/// signature, while the body and the call sites still pass it.
///
/// cast takes the `E -< X` instance and the event.  Crane emits it with no
/// parameter names at all, and with the instance gone:
///
/// template \<template \<typename\> class T1, typename T2 = void, typename T3\>
/// std::shared_ptr\<ITree\<T3\>\> cast(T1\<T3\>) {
/// return \<T2, T3\>(h);
/// ^^ `h` is the instance, which is not a parameter
/// }
///
/// The callee in that body has lost its name too.  At the call site the
/// instance is passed anyway, as an extra leading argument the declaration
/// does not have:
///
/// cast\<FailE, T1, Empty_set\>(h, FailE::fail(std::move(n)));
/// ^^ one argument too many, and undeclared
///
/// Expected: the instance to be a parameter (or to be erased consistently at
/// the call sites), and the event parameter to keep its name.
/// Actual:   error: use of undeclared identifier 'h'
/// error: expected expression
/// error: 'T2' does not refer to a value
///
/// Seen in Vellvm 128 times -- `h` 50, `h0` 31, `h1` 28, `h3` 13, `h2` 6 --
/// the largest cluster in the extracted interpreter.  Every `LLVMEvents`
/// raiser goes through it: `raise`, `raiseUB`, `raiseOOM`, `raiseLLVM`,
/// `intrinsic`, all of which are `trigger_cast` over a `-<` instance.

#include "crane_fn.h"
#include <atomic>
#include <crane_itree.h>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

struct Empty_set;
struct Nat;
struct FailE;

struct SubeventInstanceDropped {
  static std::shared_ptr<ITree<Nat>> use(const Nat &n);
};

/// Empty_set is a datatype with no inhabitant
struct Empty_set {
  Empty_set() = delete;
};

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
};

struct FailE {
  // DATA
  Nat a0;

  // ACCESSORS
  FailE clone() const { return {a0}; }

  // CREATORS
  static FailE fail(Nat a0) { return {std::move(a0)}; }
};

template <typename T1 = void, typename T3, typename CraneP0>
std::shared_ptr<ITree<T3>> cast(CraneP0 e) {
  return itree_trigger(e);
}

template <typename T2> std::shared_ptr<ITree<T2>> boom(const Nat &n) {
  return itree_bind(cast<void, Empty_set>(FailE::fail(n)), [](Empty_set)
                        -> std::shared_ptr<ITree<T2>> {
                          throw std::logic_error("absurd case");
                        });
}
