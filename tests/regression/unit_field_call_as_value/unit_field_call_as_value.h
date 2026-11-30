#pragma once
/// @file
/// Crane bug: calling a unit-returning record field (`globals_set : nat ->
/// unit`, emitted `std::function<void(Nat)>`) in a *value* position puts a
/// `void` expression into a pair.
///
/// Observed (post-pattern_binder_state_boxed install):
/// std::pair\<Nat, std::monostate\> UnitFieldCallAsValue::update(const Nat
/// \&gs) {
/// return std::make_pair(gs, globals_object.globals_set(gs));
/// Diagnostic:
/// error: no matching function for call to 'make_pair'
/// note: substitution failure <tt>with _T1 = \.\.\., _T2 = void</tt>: cannot
/// form a
/// reference to 'void'
/// The call's `void` needs to be sequenced and replaced by
/// `std::monostate{}` (or the field typed to return `std::monostate`).
///
/// Reduced from Vellvm, <tt>Semantics/Handlers/Global\.v:51-60</tt>
/// (<tt>Record debug_globals := { globals_set : map -\> unit ; \.\.\. }</tt>,
/// <tt>update_globals_ref := fun gs =\> ret (gs, globals_object\.(globals_set)
/// gs)</tt>);
/// <tt>Handlers/Local\.v</tt>'s `update_locals_ref` is the same. 2 of Vellvm's
/// 8
/// remaining errors.

#include "crane_fn.h"
#include "fn.h"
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

  bool eqb(const Nat &m) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const Nat *_loop_self = this;
    const Nat *_loop_m = &m;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return false;
        } else {
          const auto &[a00] = std::get<typename Nat::S>(_loop_m->v());
          _loop_self = crane_raw(a0);
          _loop_m = crane_raw(a00);
        }
      }
    }
  }
};

struct UnitFieldCallAsValue {
  struct debug_globals {
    crane::fn<void(Nat)> globals_set;
    crane::fn<Nat(std::monostate)> globals_get;
  };

  [[gnu::used]] static inline const debug_globals globals_object =
      debug_globals{
          [](const Nat &) { return std::monostate{}; },
          [](std::monostate) { return Nat::o(); }};
  static std::pair<Nat, std::monostate> update(const Nat &gs);
  static inline const bool is_three =
      update(Nat::s(Nat::s(Nat::s(Nat::o())))).first.eqb(
          Nat::s(Nat::s(Nat::s(Nat::o()))));
};
