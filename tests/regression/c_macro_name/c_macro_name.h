#pragma once
/// @file
/// Crane bug: a constructor whose lowercased name is a C library macro is
/// emitted unguarded, so the preprocessor eats the declaration.
///
/// `Alloca` becomes the smart constructor
///
/// static Request alloca(Nat size, Nat align, bool zeroed) { ... }
///
/// and \<alloca.h\> -- which Crane's own prelude pulls in transitively --
/// defines `alloca` as a one-argument function-like macro.
///
/// Expected: the name is mangled, or `alloca` is \#undef'd in the prologue.
/// Actual: error: too many arguments provided to function-like macro invocation
/// note: macro 'alloca' defined here (alloca.h:42)
/// error: expected expression
/// error: expected ';' at end of declaration list
///
/// Three arguments are needed to get the "too many arguments" diagnostic; at
/// one argument the call expands silently into `__alloca`.
///
/// Seen in Vellvm on `MemoryE`'s `Alloca` event: 3 macro errors plus, further
/// down, "too few template arguments for variable template 'alloca'" at every
/// call site, because the declaration never survived.

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <utility>
#include <variant>

struct Nat;
struct Request;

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

struct Request {
  // TYPES
  struct Alloca {
    Nat size;
    Nat align;
    bool zeroed;
  };

  struct Free {
    Nat addr;
  };

  using variant_t = std::variant<Alloca, Free>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Request() {}

  explicit Request(Alloca _v) : v_(std::move(_v)) {}

  explicit Request(Free _v) : v_(std::move(_v)) {}

  static Request Alloca_(Nat size, Nat align, bool zeroed) {
    return Request(Alloca{std::move(size), std::move(align), zeroed});
  }

  static Request free(Nat addr) { return Request(Free{std::move(addr)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct CMacroName {
  static inline const Request example = Request::Alloca_(
      Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))))),
      Nat::s(Nat::o()), true);
};
