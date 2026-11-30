#pragma once
/// @file
/// A user inductive named `Nat` shadows Crane's runtime `Nat`, so every
/// reference to the built-in one resolves to the user's type:
///
/// {v
/// return type of out-of-line definition ... differs from that in the
/// declaration
/// no member named 'o' in 'ShadowRuntimeNat::Nat'; did you mean '::Nat::o'?
/// v}

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <utility>
#include <variant>

struct Nat;

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O.
/// Numbers in nat can be denoted using a decimal notation;
/// e.g. `3%nat` abbreviates `S (S (S O))`
struct Nat {
  // TYPES
  struct O {};

  struct S {
    std::shared_ptr<::Nat> a0;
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

  static ::Nat o() { return ::Nat(O{}); }

  static ::Nat s(crane::shared_child_slot<::Nat> a0) {
    return ::Nat(S{a0.take()});
  }

  // MANIPULATORS
  ~Nat() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<::Nat> {
      if (auto *_alt = std::get_if<S>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<::Nat> _cur = _next(v_mut());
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

struct ShadowRuntimeNat {
  struct Nat {
    // TYPES
    struct O2 {};

    struct S2 {
      std::shared_ptr<Nat> a0;
    };

    using variant_t = std::variant<O2, S2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    Nat() {}

    explicit Nat(O2 _v) : v_(_v) {}

    explicit Nat(S2 _v) : v_(std::move(_v)) {}

    static Nat o2() { return Nat(O2{}); }

    static Nat s2(crane::shared_child_slot<Nat> a0) {
      return Nat(S2{a0.take()});
    }

    // MANIPULATORS
    ~Nat() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
        if (auto *_alt = std::get_if<S2>(&_v)) {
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

  template <typename T1, typename F1>
  static T1 Nat_rect(T1 f, F1 &&f0, const Nat &n) {
    if (std::holds_alternative<typename Nat::O2>(n.v())) {
      return f;
    } else {
      const auto &[a0] = std::get<typename Nat::S2>(n.v());
      return f0(*a0, Nat_rect<T1>(std::move(f), f0, *a0));
    }
  }

  template <typename T1, typename F1>
  static T1 Nat_rec(T1 f, F1 &&f0, const Nat &n) {
    return Nat_rect<T1>(std::move(f), f0, n);
  }

  static inline const Nat two = Nat::s2(Nat::s2(Nat::o2()));
  static ::Nat toNat(const Nat &n);
  static inline const ::Nat test = toNat(two);
};
