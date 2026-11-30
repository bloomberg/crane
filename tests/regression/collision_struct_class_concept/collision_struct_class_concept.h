#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <utility>
#include <variant>

struct Nat;
struct Ident;
/// Keyed is declared in a file whose child module `Ident` collides
/// with <tt>Cls\.ident</tt>, so everything the file declares is written inside
/// the
/// struct `AstLike`.  A concept cannot be a member, and the class's
/// declaration generates none inside a struct, the module frame around a
/// class otherwise declaring it at file scope -- but this struct has no
/// such frame.  Its concept is generated and declared at the top of the
/// file, as a nested module's are, where the instance's assertion and
/// same's constraint inside the struct can name it.
template <typename I, typename A>
concept Keyed = requires {
  { I::key_of(std::declval<A>()) } -> std::convertible_to<Nat>;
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

struct PeanoNat {
  static bool eqb(const Nat &n, const Nat &m);
};

/// Declared in a file other than `AstLike`, so that `AstLike`'s child
/// module `Ident` collides with it and `AstLike` is written as a struct.
struct Ident {
  // TYPES
  struct Global {
    Nat n;
  };

  struct Local {
    Nat n;
  };

  using variant_t = std::variant<Global, Local>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Ident() {}

  explicit Ident(Global _v) : v_(std::move(_v)) {}

  explicit Ident(Local _v) : v_(std::move(_v)) {}

  static Ident global(Nat n) { return Ident(Global{std::move(n)}); }

  static Ident local(Nat n) { return Ident(Local{std::move(n)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct AstLike {
  static bool eq(const Nat &x0_, const Nat &x1_);

  struct keyed_nat {
    static Nat key_of(Nat n) { return n; }
  };

  static_assert(Keyed<keyed_nat, Nat>);

  /// @tparam _tcI0 instance of class Keyed
  template <typename _tcI0, typename T1>
    requires Keyed<_tcI0, T1>
  static bool same(const T1 &x, const T1 &y) {
    return AstLike::eq(_tcI0::key_of(x), _tcI0::key_of(y));
  }
};

Ident to_ident(const Nat &n);
const bool check = AstLike::template same<AstLike::keyed_nat, Nat>(
    Nat::s(Nat::s(Nat::s(Nat::o()))), Nat::s(Nat::s(Nat::s(Nat::o()))));
