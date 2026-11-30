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
template <typename M>
concept MiniTyp = requires {
  typename M::t;
  {
    M::eq_dec(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<bool>;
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

/// An inductive whose capitalised C++ name is `Ident`.  It is declared here,
/// in a file other than `AstLike`, so that `AstLike`'s child module `Ident`
/// collides with it.  That collision is what turns `AstLike` into a wrapper
/// struct, which is the whole point of the test.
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

  static ::Ident global(Nat n) { return ::Ident(Global{std::move(n)}); }

  static ::Ident local(Nat n) { return ::Ident(Local{std::move(n)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct AstLike {
  struct Raw_id {
    // TYPES
    struct Name {
      Nat n;
    };

    struct Anon {
      Nat n;
    };

    using variant_t = std::variant<Name, Anon>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    Raw_id() {}

    explicit Raw_id(Name _v) : v_(std::move(_v)) {}

    explicit Raw_id(Anon _v) : v_(std::move(_v)) {}

    static Raw_id name(Nat n) { return Raw_id(Name{std::move(n)}); }

    static Raw_id anon(Nat n) { return Raw_id(Anon{std::move(n)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    Nat tag() const {
      if (std::holds_alternative<typename AstLike::Raw_id::Name>(this->v())) {
        const auto &[n0] = std::get<typename AstLike::Raw_id::Name>(this->v());
        return n0;
      } else {
        const auto &[n0] = std::get<typename AstLike::Raw_id::Anon>(this->v());
        return n0;
      }
    }
  };

  template <MiniTyp T> struct Make_UDT {
    using t = typename T::t;

    static bool eq_dec(t x0_, t x1_) {
      return T::eq_dec(std::move(x0_), std::move(x1_));
    }
  };

  struct IdentDec {
    using t = Nat;
    static bool eq_dec(const Nat &x0_, const Nat &x1_);
  };

  struct RawIDOrdDec {
    using t = Nat;
    static bool eq_dec(const Nat &x0_, const Nat &x1_);
  };

  /// The colliding child, as a functor application -- Vellvm's exact shape.
  /// The application is load-bearing: an inline <tt>Module Ident\. \.\.\. End
  /// Ident\.</tt>
  /// flattens correctly and the test would pass while testing nothing.
  using Ident = AstLike::Make_UDT<AstLike::IdentDec>;
  /// Control: same construction, non-colliding name.
  using RawIDOrd = AstLike::Make_UDT<AstLike::RawIDOrdDec>;

  /// Second manifestation: an ordinary (non-colliding, non-functor) child whose
  /// members refer to each other, as Vellvm's
  /// <tt>AstLib\.RawIDOrd\.compare</tt> calls
  /// its sibling `cmp`.  The body must come out `Ord::cmp`; a bare `cmp(x, y)`
  /// means no wrapper formed and the file is testing nothing.
  struct Ord {
    using t = AstLike::Raw_id;
    static bool cmp(const AstLike::Raw_id &x, const AstLike::Raw_id &y);
    static bool compare(const AstLike::Raw_id &x, const AstLike::Raw_id &y);
  };
};

/// Forces `ident` into the extracted unit so its C++ name `Ident` is there to
/// collide with `AstLike`'s child module.
::Ident to_ident(const AstLike::Raw_id &k);
/// The colliding child's member and the non-colliding child's member, named
/// from another file in the same expression.  <tt>RawIDOrd\.eq_dec</tt> is the
/// control: it is the same construction under a name nothing collides with,
/// so it must come out qualified with the child either way.
std::pair<::Ident, std::pair<std::pair<bool, bool>, bool>>
both(const AstLike::Raw_id &k);
