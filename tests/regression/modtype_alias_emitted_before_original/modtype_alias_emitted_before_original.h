#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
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

/// The original.  tag is here so the file has a term-level declaration, and
/// so is reached for a reason other than the module type -- which is what puts
/// this file's entry in the dependency graph at all, and is half of what
/// inverted the order.
template <typename M>
concept DecOrig = requires {
  typename M::t;
  {
    M::eq_dec(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<bool>;
};
const Nat tag =
    Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))));

struct PeanoNat {
  static bool eq_dec(const Nat &n, const Nat &m);
};

/// A bare module-type alias, and nothing else in the file.
///
/// Mirrors <tt>Stdlib/Structures/DecidableType\.v:26</tt>
///
/// Module Type DecidableType := Equalities.DecidableTypeOrig.
///
/// Emitted as `concept Dec = DecOrig<M>;`, so it cannot precede `DecOrig`.
template <typename M>
concept Dec = DecOrig<M>;

/// The alias has to be reached, not merely declared: a declaration nothing
/// names is never emitted, and the test would pass vacuously.
template <Dec X> struct Make {
  static bool same(typename X::t a, typename X::t b) {
    if (X::eq_dec(std::move(a), std::move(b))) {
      return true;
    }
    return false;
  }
};

struct NatDec {
  using t = Nat;
  static bool eq_dec(const t &x0_, const t &x1_);
};

using MN = Make<NatDec>;
/// A file whose only declaration is a bare module-type alias was written ahead
/// of the file it aliases:
///
/// concept Dec = DecOrig\<M\>;       // use
/// concept DecOrig = requires ...  // definition, two lines later
///
/// giving `error: use of undeclared identifier 'DecOrig'`.
///
/// Files are emitted in the order {!Structure_analysis.topological_sort}
/// settles, and its walk over a module's contents returned nothing at all for
/// a module type.  So `Alias` named no other file, sorted with the roots, and
/// was written in the first batch -- ahead of `Orig`, which does name another
/// file, because `tag` is a `nat`.  One transposition, and only between a file
/// with no dependencies and a file with one.
///
/// Seen in Vellvm at <tt>vellvm_bench\.h:1560</tt>, `concept DecidableType =
/// DecidableTypeOrig<M>`, where the definition is at 1852.
bool go(const Nat &x0_, const Nat &x1_);
const Nat tag2 = tag;
