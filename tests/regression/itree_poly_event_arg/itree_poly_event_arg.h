#pragma once
/// @file
/// Crane bug: a function polymorphic in the event type emits a callee with no
/// name at all, and leaks the erased event index as a template parameter it
/// then applies to two arguments.
///
/// f is `ItreeRetGo`'s program with `E` left free.  The reified backend
/// erases the event index -- `itree E R` is `ITree<R>` whatever `E` is -- so
/// `E` should not reach the C++ signature.  Instead it becomes `T1`, and the
/// `Ret` call site loses its callee:
///
/// template \<typename T1\>
/// std::shared_ptr\<ITree\<Nat\>\> f(const std::shared_ptr\<ITree\<Nat\>\> \&x)
/// {
/// return itree_bind(x, [](Nat a) {
/// return std::shared_ptr\<ITree\<std::any\>\>::go(
/// \<T1\<std::any, std::any\>, Nat, std::shared_ptr\<ITree\<Nat\>\>\>(
/// std::any(Nat::s(a))));
/// });
/// }
///
/// Three things are wrong on that one call: the name before `<` is missing,
/// `T1` is declared as a plain `typename` but applied as a template, and it
/// is applied to two arguments where the event index takes one.
///
/// Expected: no `T1` parameter at all, and the `Ret` to be spelled the way it
/// is in `itree_ret_go`.
/// Actual:   error: expected expression
/// error: 'Nat' does not refer to a value
/// error: expected '(' for function-style cast or type construction
/// (plus the `itree_ret_go` errors, which this also shows)
///
/// Seen in Vellvm as 251 x "expected expression" and 159 x "use of undeclared
/// identifier", the two largest clusters; the leaked parameter appears as
/// `MonadIter<T1>` and `_default_nan_64_F<T1>` with `T1` never declared.

#include "crane_fn.h"
#include <atomic>
#include <crane_itree.h>
#include <memory>
#include <utility>
#include <variant>

struct Nat;

struct ItreePolyEventArg {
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

std::shared_ptr<ITree<Nat>> f(std::shared_ptr<ITree<Nat>> x);
