#pragma once
/// @file

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
template <typename A> struct Box;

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

struct PeanoNat {
  static bool eqb(const Nat &n, const Nat &m);
};

/// A polymorphic inductive at namespace scope.  Its wrapper holds nothing but
/// the struct, so the two are written as one -- a <tt>template \<\.\.\.\>
/// struct Box</tt>
/// with no enclosing name, which is the branch an out-of-line member's
/// qualifier has to agree with.
template <typename A> struct Box {
  // TYPES
  struct Bx {
    A a0;
  };

  struct Bnil {};

  using variant_t = std::variant<Bx, Bnil>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Box() {}

  explicit Box(Bx _v) : v_(std::move(_v)) {}

  explicit Box(Bnil _v) : v_(_v) {}

  template <typename CraneU>
  Box(const Box<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Box<CraneU>::Bx>(_other.v())) {
            const auto &[a0] = std::get<typename Box<CraneU>::Bx>(_other.v());
            return Bx{[&]() -> A {
              if constexpr (crane_convertible<A, const CraneU &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            return Bnil{};
          }
        }()) {}

  static Box<A> bx(A a0) { return Box<A>(Bx{std::move(a0)}); }

  static Box<A> bnil() { return Box<A>(Bnil{}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  /// This file's name begins with the inductive's, which is what makes its
  /// top-level functions candidates to become methods of `box`'s struct.  The
  /// body names <tt>Tally\.bump</tt>, which lives in `Aux`'s struct -- emitted
  /// after
  /// every global-scope type, and unable to move in front of `box`.
  Nat size() const;

  Nat raw_size() const {
    if (std::holds_alternative<typename Box<A>::Bx>(this->v())) {
      return Nat::s(Nat::o());
    } else {
      return Nat::o();
    }
  }
};

struct Tally {
  /// The back edge, inside the very module the method body names: a by-value
  /// `box nat` field, so this struct needs `box` complete and cannot be moved
  /// in front of it.
  struct boxed {
    Box<Nat> unbox;
  };

  /// No `box` argument, so it stays in this struct rather than being promoted
  /// onto the datatype.
  static Nat bump(const Nat &n);
};

Box<Nat> roundtrip(Box<Nat> x);
bool sz_is(const Box<Nat> &b, const Nat &n);
Box<Nat> round(Box<Nat> x0_);

template <typename A> Nat Box<A>::size() const {
  return Tally::bump(this->raw_size());
}
