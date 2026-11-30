#pragma once
/// @file
/// A lifted helper constrained by a type class, whose forward declaration is
/// written ahead of the concept that constrains it.
///
/// {v
/// template \<Params _tcI0, typename T1\> auto _walk_mk(const T1 _x);
/// ...
/// template \<typename I\> concept Params = requires { ... };
/// v}
///
/// {v
/// ./lifted_spec_before_class_concept.h:16:11: error: unknown type name
/// 'Params'
/// v}
///
/// Two facts meet.  A lifted helper's spec is emitted ahead of {e every}
/// section, deliberately and unconditionally: its definition goes after the
/// struct it came out of, and its callers are that struct's members, so there
/// is no position for the definition that is also before the calls.  And a
/// type class declared at file scope became a concept in the ordinary
/// declaration stream, in source order, which here is after the helper's
/// spec.
///
/// A struct in that position is repaired by its forward declaration, which is
/// why the same ordering is already safe for `struct natParams`.  A concept
/// has no forward declaration --- C++ does not admit one --- so the only
/// repair is to move the concept, and the only place it can move to that is
/// ahead of an unconditional prologue is the top of the file.  Which is where
/// a {e nested} module's type-class concepts already went, for the unrelated
/// reason that a concept cannot be declared inside a struct; this adds the
/// file-scope case to the same destination.
///
/// Only at file scope.  Inside a struct, {!Cpp.pp_structure_elements} has
/// already decided between hoisting the concept and holding it back behind
/// the struct whose types its `requires` clause names, and it can tell those
/// apart where the declaration stream cannot.
///
/// {b The test would not have existed without a wrong guess.}  It was written
/// to reproduce an undeducible return-only template parameter and does not:
/// `T1` turns out deducible from the value argument.  What it does reproduce
/// is this, found by reading the diagnostic it actually produced rather than
/// the one it was written for.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <utility>
#include <variant>

struct Nat;
template <typename A> struct Tagged;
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

/// `A` is phantom: it is in `tagged A`'s type and in no field, so a lambda
/// returning one has a type variable no argument mentions.
template <typename A> struct Tagged {
  // DATA
  Nat a0;

  // ACCESSORS
  Tagged<A> clone() const { return {a0}; }

  template <typename CraneU> operator Tagged<CraneU>() const { return {a0}; }

  // CREATORS
  static Tagged<A> tag(Nat a0) { return {std::move(a0)}; }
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
Tagged<T1> walk_crane_mk(const typename _tcI0::addr) {
  return Tagged<T1>::tag(Nat::s(Nat::o()));
}

/// @tparam _tcI0 instance of class Params
template <Params _tcI0>
Tagged<Box<typename _tcI0::addr>> walk(const Nat &n,
                                       const typename _tcI0::addr &a) {
  if (std::holds_alternative<typename Nat::O>(n.v())) {
    return walk_crane_mk<_tcI0, Box<typename _tcI0::addr>>(a);
  } else {
    return walk_crane_mk<_tcI0, Box<typename _tcI0::addr>>(_tcI0::bump(a));
  }
}

struct natParams {
  using addr = Nat;

  static Nat zero() { return Nat::o(); }

  static Nat bump(Nat x) { return Nat::s(std::move(x)); }
};

static_assert(Params<natParams>);

struct LiftedSpecBeforeClassConcept {
  static inline const Tagged<Box<typename natParams::addr>> run =
      walk<natParams>(Nat::s(Nat::o()), Nat::o());
};
