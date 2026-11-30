#pragma once
/// @file
/// A let-bound lambda that lifts, inside a class-parameterised function, with
/// the class instance free in its body.
///
/// Vellvm install \#10 (§190) turned eighteen of thirty-one errors into one
/// family: five lifted helpers declared `const Params _tcI0` as a value
/// parameter and called as `f<_tcI0>(a0, _tcI0)`.  A concept is not a type, so
/// the parameter is ill-formed; it also shadows the template parameter it is
/// named after, and every use in the body then resolves to the value.
///
/// `tests/regression/bind_continuation_binder_from_class_field` fixed exactly
/// this on the lifted-{e fix} path and could not see it here, because its
/// `fix` calls the enclosing `Fixpoint` and so stays inline.  The lifted-{e
/// lambda} path is separate code and had the same defect.  This file is the
/// lambda half, and it is the shape the Vellvm sites actually have: the
/// lifted thing is a `let`-bound function, not a `fix`.
///
/// {b The differential, run before the fix existed and reproduced after it.}
/// With the class-instance exclusion disabled and nothing else changed, this
/// file emits
///
/// {v
/// auto _walk_step(const T1, const typename _tcI0::addr x,
/// const Params _tcI0) {
/// v}
///
/// --- the Vellvm signature exactly, with its three diagnostics: "expected
/// 'auto' or 'decltype(auto)' after concept name", "declaration of '_tcI0'
/// shadows template parameter", and the unused parameter.  With the exclusion
/// on, the parameter is absent and the instance travels only as the explicit
/// template argument it already was.
///
/// {b Why one filter now serves both paths.}  The exclusion, the `Tdummy` one
/// and the void one are all answers to the same question --- which free rels
/// of a lifted body are values there is anything to pass --- so they live in
/// <tt>Translation\.lifted_free_vars</tt> and both lift sites call it. Having
/// fixed
/// the `fix` path alone once already, the duplicate was the defect.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <utility>
#include <variant>

struct Nat;
template <typename addr> struct Box;
struct natParams;
using addr = crane::obj;
template <typename I>
concept Params = requires {
  typename I::addr;
  {
    I::bump(std::declval<typename I::addr>())
  } -> std::convertible_to<typename I::addr>;
} && (requires {
  {
    I::zero()
  }
  -> std::convertible_to<typename I::addr>;
} || requires {
  {
    I::zero
  }
  -> std::convertible_to<typename I::addr>;
});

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

template <typename addr> struct Box {
  // DATA
  addr a0;

  // ACCESSORS
  Box<addr> clone() const { return {a0}; }

  template <typename CraneU> operator Box<CraneU>() const { return {a0}; }

  // CREATORS
  static Box<addr> box0(addr a0) { return {std::move(a0)}; }
};

template <Params _tcI0, typename T1>
Box<typename _tcI0::addr> walk_crane_step(const T1,
                                          const typename _tcI0::addr x) {
  return Box<typename _tcI0::addr>::box0(_tcI0::bump(x));
}

/// `step` is `let`-bound, {e polymorphic} in its own `A` --- which is what
/// sends it down the lift path rather than out as a `std::function` --- and
/// the class instance is free in its body.  Vellvm's
/// `_denote_exp_denote_exp_base` has exactly this shape: its own `typename T1`
/// on top of the enclosing `Params _tcI0`.
///
/// @tparam _tcI0 instance of class Params
template <Params _tcI0>
Box<typename _tcI0::addr> walk(const Nat &n, const typename _tcI0::addr &a) {
  if (std::holds_alternative<typename Nat::O>(n.v())) {
    return walk_crane_step<_tcI0>(Nat::o(), a);
  } else {
    return walk_crane_step<_tcI0>(true, _tcI0::bump(a));
  }
}

struct natParams {
  using addr = Nat;

  static Nat zero() { return Nat::o(); }

  static Nat bump(Nat x) { return Nat::s(std::move(x)); }
};

static_assert(Params<natParams>);

struct LiftedLambdaPassesClassInstance {
  static inline const Box<typename natParams::addr> run =
      walk<natParams>(Nat::s(Nat::o()), Nat::o());
};
