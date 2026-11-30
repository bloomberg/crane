#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <utility>
#include <variant>

struct Nat;
struct Collider;
struct Raw_id;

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

/// The inductive whose name collides with `AstLib`'s first child, which is
/// what forces `AstLib` to be emitted as a wrapper struct at all.
struct Collider {
  // TYPES
  struct Tag0 {};

  struct Tag1 {
    Nat a0;
  };

  using variant_t = std::variant<Tag0, Tag1>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Collider() {}

  explicit Collider(Tag0 _v) : v_(_v) {}

  explicit Collider(Tag1 _v) : v_(std::move(_v)) {}

  static Collider tag0() { return Collider(Tag0{}); }

  static Collider tag1(Nat a0) { return Collider(Tag1{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct PeanoNat {
  static bool leb(const Nat &n, const Nat &m);
  static bool eq_dec(const Nat &n, const Nat &m);
};

struct Raw_id {
  // TYPES
  struct Name {
    Nat a0;
  };

  struct Anon {
    Nat a0;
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

  static Raw_id name(Nat a0) { return Raw_id(Name{std::move(a0)}); }

  static Raw_id anon(Nat a0) { return Raw_id(Anon{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  bool raw_id_dec(const Raw_id &y) const;
};

struct AstLib {
  static Nat pick(Nat a, Nat b);

  /// Not colliding: the printer nests it inside the same wrapper struct, and
  /// the
  /// registration loop never sees it.
  struct RawIDOrd {
    using t = Raw_id;
    static bool eq_dec(const t &x0_, const t &x1_);
  };

  /// The file's own top-level declaration: the half that is registered.
  static bool eq_dec_raw_id(const Raw_id &a, const Raw_id &b);
};

/// The bystander, seen from outside: the one reference of the four that comes
/// out unqualified.
bool via_non_colliding(const Raw_id &a, const Raw_id &b);
Nat via_colliding(Nat x0_, Nat x1_);
bool via_file(const Raw_id &x0_, const Raw_id &x1_);
/// Keeps <tt>Coll\.Collider</tt> alive, so the collision it causes is real.
Nat keep_coll(const Collider &r);

inline bool Raw_id::raw_id_dec(const Raw_id &y) const {
  if (std::holds_alternative<typename Raw_id::Name>(this->v())) {
    const auto &[a0] = std::get<typename Raw_id::Name>(this->v());
    if (std::holds_alternative<typename Raw_id::Name>(y.v())) {
      const auto &[a00] = std::get<typename Raw_id::Name>(y.v());
      if (PeanoNat::eq_dec(a0, a00)) {
        return true;
      }
      return false;
    } else {
      return false;
    }
  } else {
    const auto &[a0] = std::get<typename Raw_id::Anon>(this->v());
    if (std::holds_alternative<typename Raw_id::Name>(y.v())) {
      return false;
    } else {
      const auto &[a00] = std::get<typename Raw_id::Anon>(y.v());
      if (PeanoNat::eq_dec(a0, a00)) {
        return true;
      }
      return false;
    }
  }
}
