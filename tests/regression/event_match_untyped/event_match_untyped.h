#pragma once
/// @file
/// Crane bug: a reified `Vis` event matched where it is bound has no type.
///
/// The `itreeF` custom match binds the event as a `crane_event` -- a thunk
/// plus a `template <typename E> operator E()` that recovers the real event
/// type lazily.  That works wherever the event is {e used} at a type: handed
/// to a function whose parameter says what it is, the conversion fires and
/// the right thing arrives.
///
/// Matching on the event in the branch that binds it is the case with no such
/// site.  The match is compiled against the event inductive, so it reaches for
/// the variant accessor, and a `crane_event` has none:
///
/// error: no member named 'v' in 'crane_event'
///
/// Seen 3 times in Vellvm, all on one binder in
/// <tt>Recursion\.interp_mrec</tt>.
/// The sibling reduction `event_param_dropped` stays green precisely because
/// it passes the event to `exc_of_event`, whose parameter supplies the type.
///
/// Expected: extracted C++ compiles.
/// Actual:   error: no member named 'v' in 'crane_event'

#include "crane_fn.h"
#include <atomic>
#include <crane_itree.h>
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

struct EventMatchUntyped {
  struct IOE {
    // TYPES
    struct Rd {};

    struct Wr {
      Nat a0;
    };

    using variant_t = std::variant<Rd, Wr>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    IOE() {}

    explicit IOE(Rd _v) : v_(_v) {}

    explicit IOE(Wr _v) : v_(std::move(_v)) {}

    static IOE rd() { return IOE(Rd{}); }

    static IOE wr(Nat a0) { return IOE(Wr{std::move(a0)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  /// The event is matched in the very branch that binds it, so nothing
  /// downstream says what type it has.
  static Nat weight(const std::shared_ptr<ITree<Nat>> &t);
};
