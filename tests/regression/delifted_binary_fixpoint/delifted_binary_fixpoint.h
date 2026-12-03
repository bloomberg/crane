#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <utility>
#include <variant>

struct Positive;

/// A local fixpoint of two arguments that is not lifted to a helper, because
/// its return type is recovered from its body. Every other de-lifted fixpoint
/// in the suite is unary, and a unary one cannot show whether the self-call
/// passes all of its arguments: `_self_go(_self_go, p)(x)` and
/// `_self_go(_self_go, p, x)` differ only from arity two up.
///
/// This does not reproduce the curried spine -- the optimiser uncurries this
/// body before translation sees it, whichever way the recursion is written. It
/// covers the arity-two de-lift path, which nothing else did.
struct DeliftedBinaryFixpoint {
  static bool same(const Positive &a, const Positive &b);
};

/// `positive` is a datatype representing the strictly positive integers in a
/// binary way. Starting from 1 (represented by `xH`), one can add a new least
/// significant digit via `xO` (digit 0) or `xI` (digit 1). Numbers in
/// `positive` will also be denoted using a decimal notation; e.g. `6%positive`
/// will abbreviate `xO (xI xH)`.
struct Positive {
  // TYPES
  struct XI {
    std::shared_ptr<Positive> a0;
  };

  struct XO {
    std::shared_ptr<Positive> a0;
  };

  struct XH {};

  using variant_t = std::variant<XI, XO, XH>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Positive() {}

  explicit Positive(XI _v) : v_(std::move(_v)) {}

  explicit Positive(XO _v) : v_(std::move(_v)) {}

  explicit Positive(XH _v) : v_(_v) {}

  static Positive xi(crane::shared_child_slot<Positive> a0) {
    return Positive(XI{a0.take()});
  }

  static Positive xo(crane::shared_child_slot<Positive> a0) {
    return Positive(XO{a0.take()});
  }

  static Positive xh() { return Positive(XH{}); }

  // MANIPULATORS
  ~Positive() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Positive> {
      if (auto *_alt = std::get_if<XI>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<XO>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Positive> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Positive(const Positive &) = default;
  Positive &operator=(const Positive &) = default;
  Positive(Positive &&) = default;
  Positive &operator=(Positive &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};
