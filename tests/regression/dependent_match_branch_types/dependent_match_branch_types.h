#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <stdexcept>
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

/// A match with a `return` clause computing a *different* type per branch is
/// given one C++ return type for all branches — the one the use site wants.
/// The `vnil` branch returns `tt`, whose type is `unit`, and clang rejects "no
/// viable conversion from returned value of type 'Unit' to function return
/// type 'Nat'".  Dependent matches whose branches agree on a type extract
/// fine.
struct DependentMatchBranchTypes {
  struct vec {
    // TYPES
    struct Vnil {};

    struct Vcons {
      Nat n;
      Nat a1;
      std::shared_ptr<vec> a2;
    };

    using variant_t = std::variant<Vnil, Vcons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    vec() {}

    explicit vec(Vnil _v) : v_(_v) {}

    explicit vec(Vcons _v) : v_(std::move(_v)) {}

    static vec vnil() { return vec(Vnil{}); }

    static vec vcons(Nat n, Nat a1, crane::shared_child_slot<vec> a2) {
      return vec(Vcons{std::move(n), std::move(a1), a2.take()});
    }

    // MANIPULATORS
    ~vec() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<vec> {
        if (auto *_alt = std::get_if<Vcons>(&_v)) {
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a2);
          }
        }
        return nullptr;
      };
      std::shared_ptr<vec> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    vec(const vec &) = default;
    vec &operator=(const vec &) = default;
    vec(vec &&) = default;
    vec &operator=(vec &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename F1>
  static T1 vec_rect(T1 f, F1 &&f0, const Nat &, const vec &v) {
    if (std::holds_alternative<typename vec::Vnil>(v.v())) {
      return f;
    } else {
      const auto &[n1, a1, a2] = std::get<typename vec::Vcons>(v.v());
      return f0(n1, a1, *a2, vec_rect<T1>(std::move(f), f0, n1, *a2));
    }
  }

  template <typename T1, typename F1>
  static T1 vec_rec(T1 f, F1 &&f0, const Nat &_x, const vec &v) {
    return vec_rect<T1>(std::move(f), f0, _x, v);
  }

  static Nat hd(const Nat &_x, const vec &v);
  static inline const Nat run = hd(
      Nat::o(), vec::vcons(Nat::o(), Nat::s(Nat::s(Nat::s(Nat::s(
                                         Nat::s(Nat::s(Nat::s(Nat::o()))))))),
                           vec::vnil()));
};
