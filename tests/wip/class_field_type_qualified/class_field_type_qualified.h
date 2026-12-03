#pragma once
/// @file
/// Crane bug, found extracting qedb (Q*cert's `foreign_runtime` pattern): a
/// type-class field `T : Set` typing an inductive's constructor is emitted as
/// the global alias `using T = crane::obj;`, but the out-of-line definition of
/// `g` in the .cpp spells it `ClassFieldTypeQualified::T`, which names nothing:
/// `error: no member named 'T'`. Does not reproduce with a one-field class (its
/// projection reduces away), nor with the class declared inside the extracted
/// module. Expected: compiles. Present at dd3e87779.

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <utility>
#include <variant>

using T = crane::obj;
struct Nat;
template <typename T> struct E;

struct ClassFieldTypeQualified {
  static Nat g(const E<T> &_x);
};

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

template <typename T> struct E {
  // DATA
  T a0;

  // ACCESSORS
  E<T> clone() const { return {a0}; }

  template <typename U> operator E<U>() const { return {a0}; }

  // CREATORS
  static E<T> e0(T a0) { return {std::move(a0)}; }
};
