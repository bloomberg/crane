#pragma once
/// @file
/// Crane bug: under the reified ITree backend, `Ret` is emitted as a static
/// member of `std::shared_ptr`, which has no such member, and `itree_bind`'s
/// continuation is given a `void` return type.
///
/// This is the smallest ITree program there is -- one `bind` over one `Ret`,
/// at a concrete event type, inside a module -- and it does not compile.
///
/// return itree_bind(
/// `=`() mutable -\> std::shared_ptr\<ITree\<Nat\>\> {
/// return std::shared_ptr\<ITree\<std::any\>\>::go(
/// (std::any(std::move(n))));
/// }(),
/// [](Nat a) {
/// return std::shared_ptr\<ITree\<std::any\>\>::go(
/// (std::any(Nat::s(a))));
/// });
///
/// Expected: `Ret` to name the reified constructor --
/// <tt>ITree\<T\>::ret(\.\.\.)</tt> or
/// whatever the runtime spells it -- and `itree_bind` to accept a
/// continuation returning `std::shared_ptr<ITree<T>>`.
/// Actual: error: no member named 'go' in
/// 'std::shared_ptr\<ITree\<std::any\>\>'
/// error: no viable conversion from returned value of type
/// 'decltype(k(std::declval\<Nat\>()))' (aka 'void') to
/// function return type 'std::shared_ptr\<ITree\<Nat\>\>'
///
/// Seen in Vellvm as 56 x "no member named 'X' in the global namespace" and a
/// large share of the 743 errors in the extracted interpreter; every use of
/// the ITree monad goes through this.
///
/// See also `itree_poly_event_arg` and `itree_nested_bind_instance`, which add
/// one Rocq construct each on top of this one.

#include "crane_fn.h"
#include <atomic>
#include <crane_itree.h>
#include <memory>
#include <utility>
#include <variant>

struct Nat;

struct ItreeRetGo {
  static std::shared_ptr<ITree<Nat>> use(const Nat &n);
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
