#pragma once
/// @file
/// A type abstraction inside a type abstraction: the inner one reads a
/// term variable the outer one bound, whose type is the outer
/// abstraction's variable, not the inner one's.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

enum class Bool0;
struct Nat;
template <typename A, typename B> struct Prod;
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
};

/// `prod A B`, written `A * B`, is the product of `A` and `B`;
/// the pair `pair A B a b` of `a` and `b` is abbreviated `(a,b)`
template <typename A, typename B> struct Prod {
  // DATA
  A a0;
  B a1;

  // ACCESSORS
  Prod<A, B> clone() const { return {a0, a1}; }

  template <typename CraneU0, typename CraneU1>
  operator Prod<CraneU0, CraneU1>() const {
    return {[&]() -> CraneU0 {
              if constexpr (crane_convertible<CraneU0, const A &>) {
                return crane_convert<CraneU0>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> CraneU1 {
              if constexpr (crane_convertible<CraneU1, const B &>) {
                return crane_convert<CraneU1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static Prod<A, B> pair(A a0, B a1) { return {std::move(a0), std::move(a1)}; }

  A fst() const {
    const auto &[a0, _] = *this;
    return a0;
  }

  B snd() const {
    const auto &[_, a1] = *this;
    return a1;
  }
};

struct Rank2NestedAbstraction {
  template <typename F0> static Nat app1(F0 &&h) {
    return h(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))));
  }

  template <typename F0> static Nat outer(F0 &&k) { return k(Bool0::TRUE_); }

  static inline const Nat test = []() {
    return outer([]<typename T>(T x) -> Nat {
      return app1([=, x = std::move(x)]<typename U>(const U &u) -> U {
        return Prod<U, T>::pair(u, x).fst();
      });
    });
  }();

  template <typename F0> static Bool0 outer2(F0 &&k) { return k(Bool0::TRUE_); }

  static inline const Bool0 test2 = []() {
    return outer2([]<typename T>(T x) -> T {
      return Prod<Nat, T>::pair(
          app1([=]<typename U>(const U &u) -> U {
            return Prod<U, T>::pair(u, x).fst();
          }),
          x)
                 .snd();
    });
  }();
};
