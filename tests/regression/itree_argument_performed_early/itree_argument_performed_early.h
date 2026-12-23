#pragma once
/// @file
/// Regression, found moving qedb's driver into Rocq: an itree passed as an
/// argument was performed before the call, as `when(b, probe())`, so the event
/// happened even when `b` was false, and `when` took a `std::monostate`. A
/// parameter whose type is an action now takes it suspended: `when` takes a
/// callable it runs only when `b` is true, and each argument there is a lambda.
/// `prog false` performs nothing, `prog true` performs the event once, and
/// `rep n` performs it `n` times.

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <probe_itree_argument_performed_early.h>
#include <type_traits>
#include <utility>
#include <variant>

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

struct ItreeArgumentPerformedEarly {
  template <typename F> static void when(bool b, F &&t) {
    if (b) {
      t();
    }
  }

  static void prog(bool b);

  template <typename F>
    requires std::is_invocable_r_v<std::monostate, F &>
  static void rep(const Nat &n, F &&t) {
    if (std::holds_alternative<Nat::O>(n.v())) {
      return;
    }
    const auto &[n0] = std::get<Nat::S>(n.v());
    t();
    rep(*n0, t);
  }

  static void prog_rep(const Nat &n);
};
