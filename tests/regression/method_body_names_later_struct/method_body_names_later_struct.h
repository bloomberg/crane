#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <utility>
#include <variant>

struct Nat;
enum class Comparison;
struct Zed;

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

enum class Comparison { EQ, LT, GT };

struct PeanoNat {
  static Comparison compare(const Nat &n, const Nat &m);
};

struct Zed {
  // TYPES
  struct Zp {
    Nat a0;
  };

  struct Zn {
    Nat a0;
  };

  using variant_t = std::variant<Zp, Zn>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Zed() {}

  explicit Zed(Zp _v) : v_(std::move(_v)) {}

  explicit Zed(Zn _v) : v_(std::move(_v)) {}

  static Zed zp(Nat a0) { return Zed(Zp{std::move(a0)}); }

  static Zed zn(Nat a0) { return Zed(Zn{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  /// This file's name begins with the inductive's, which is what makes its
  /// top-level functions candidates to become methods of `zed`'s struct.  The
  /// body names <tt>Zed\.norm</tt>, which lives in `Arith`'s struct -- emitted
  /// after
  /// every global-scope type, and unable to move in front of `zed`.
  bool le_dec(const Zed &y) const;
  Comparison raw_cmp(const Zed &y) const;
};

struct Arith {
  /// No `zed` argument, so it stays behind in that struct.
  static Comparison norm(Comparison c);
  static Zed roundtrip(Zed x);
};

bool le(const Zed &x0_, const Zed &x1_);
Zed round(Zed x0_);

inline bool Zed::le_dec(const Zed &y) const {
  switch (Arith::norm(this->raw_cmp(y))) {
  case Comparison::GT: {
    return false;
  }
  default: {
    return true;
  }
  }
}

inline Comparison Zed::raw_cmp(const Zed &y) const {
  if (std::holds_alternative<typename Zed::Zp>(this->v())) {
    const auto &[a0] = std::get<typename Zed::Zp>(this->v());
    if (std::holds_alternative<typename Zed::Zp>(y.v())) {
      const auto &[a00] = std::get<typename Zed::Zp>(y.v());
      return PeanoNat::compare(a0, a00);
    } else {
      return Comparison::GT;
    }
  } else {
    const auto &[a0] = std::get<typename Zed::Zn>(this->v());
    if (std::holds_alternative<typename Zed::Zp>(y.v())) {
      return Comparison::LT;
    } else {
      const auto &[a00] = std::get<typename Zed::Zn>(y.v());
      return PeanoNat::compare(a00, a0);
    }
  }
}
