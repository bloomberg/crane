#pragma once
/// @file
/// A natural transformation's codomain is a type constructor the caller
/// chooses, and nothing in the call's arguments names it.
///
/// `case_` takes `f : E ~> M` and `g : F ~> M` and produces `E +' F ~> M`.
/// `M` becomes a template template parameter, and it occurs only in the
/// return type -- never in a value parameter -- so a call site can neither
/// supply it nor have it deduced.  What does pin it is the handler: `f` is a
/// polymorphic function object, so `std::invoke_result_t<F0 &, T1<T4> &>` is
/// `M X` at this very instantiation, and the parameter is dropped:
///
/// template \<template \<typename\> class T1, template \<typename\> class T2,
/// typename T4, typename F0, typename F1\>
/// static std::invoke_result_t\<F0 \&, T1\<T4\> \&\>
/// case_(F0 \&\&f, F1 \&\&g, const Sum1\<T1, T2, T4\> \&ab);
///
/// The handlers are the other half of the same story.  Each is rank-2 -- a
/// `forall X` extraction hands over as `Tunknown` -- and is emitted as a
/// lambda with a template parameter of its own, so the erased position is a
/// type the call deduces rather than a `std::any` the body has to guess:
///
/// []\<typename _X\>(const ReqA\<_X\> \&e) { ... }
///
/// The `requires` clauses go with the template template parameter they were
/// written in terms of: <tt>std::is_invocable_r_v\<T3\<std::any\>, F0 \&,
/// \.\.\.\></tt> is
/// not a weaker statement of the handler's type but a false one, since the
/// body applies `f` at the function's own `X`.
///
/// Reduced from Vellvm, where ITree's `case_` and `Handler` combinators are
/// used at six call sites that all failed this way.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct Nat;
template <typename E, typename F, typename X> struct Sum1;
template <typename X> struct ReqA;
template <typename X> struct ReqB;

struct UndeducibleTtReturn {
  static std::optional<Nat>
  use(const Sum1<ReqA<crane::obj>, ReqB<crane::obj>, Nat> &ab);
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

template <typename E, typename F, typename X> struct Sum1 {
  // TYPES
  struct Inl1 {
    crane::rebind_t<E, X> e;
  };

  struct Inr1 {
    crane::rebind_t<F, X> f;
  };

  using variant_t = std::variant<Inl1, Inr1>;
  using crane_family_tag = void;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum1() {}

  explicit Sum1(Inl1 _v) : v_(std::move(_v)) {}

  explicit Sum1(Inr1 _v) : v_(std::move(_v)) {}

  template <typename CraneU0, typename CraneU1, typename CraneU2>
  Sum1(const Sum1<CraneU0, CraneU1, CraneU2> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<
                  typename Sum1<CraneU0, CraneU1, CraneU2>::Inl1>(_other.v())) {
            const auto &[e] =
                std::get<typename Sum1<CraneU0, CraneU1, CraneU2>::Inl1>(
                    _other.v());
            return Inl1{[&]() -> E {
              if constexpr (crane_convertible<E, const CraneU0 &>) {
                return crane_convert<E>(e);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[f] =
                std::get<typename Sum1<CraneU0, CraneU1, CraneU2>::Inr1>(
                    _other.v());
            return Inr1{[&]() -> F {
              if constexpr (crane_convertible<F, const CraneU1 &>) {
                return crane_convert<F>(f);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Sum1<E, F, X> inl1(crane::rebind_t<E, X> e) {
    return Sum1<E, F, X>(Inl1{std::move(e)});
  }

  static Sum1<E, F, X> inr1(crane::rebind_t<F, X> f) {
    return Sum1<E, F, X>(Inr1{std::move(f)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Handler {
  template <typename T1, typename T2, typename T4, typename F0, typename F1>
  static std::invoke_result_t<F0 &, std::type_identity<T4>,
                              crane::rebind_t<T1, T4> &>
  case_(F0 &&f, F1 &&g, const Sum1<T1, T2, T4> &ab);
};

template <typename X> struct ReqA {
  // DATA
  X x;

  // ACCESSORS
  ReqA<X> clone() const { return {x}; }

  template <typename CraneU> operator ReqA<CraneU>() const {
    return {[&]() -> CraneU {
      if constexpr (crane_convertible<CraneU, const X &>) {
        return crane_convert<CraneU>(x);
      } else {
        throw std::logic_error("unreachable: inactive constructor field at "
                               "this instantiation");
      }
    }()};
  }

  // CREATORS
  static ReqA<X> mka(X x) { return {std::move(x)}; }
};

template <typename X> struct ReqB {
  // DATA
  X x;

  // ACCESSORS
  ReqB<X> clone() const { return {x}; }

  template <typename CraneU> operator ReqB<CraneU>() const {
    return {[&]() -> CraneU {
      if constexpr (crane_convertible<CraneU, const X &>) {
        return crane_convert<CraneU>(x);
      } else {
        throw std::logic_error("unreachable: inactive constructor field at "
                               "this instantiation");
      }
    }()};
  }

  // CREATORS
  static ReqB<X> mkb(X x) { return {std::move(x)}; }
};

template <typename T1, typename T2, typename T4, typename F0, typename F1>
std::invoke_result_t<F0 &, std::type_identity<T4>, crane::rebind_t<T1, T4> &>
Handler::case_(F0 &&f, F1 &&g, const Sum1<T1, T2, T4> &ab) {
  if (std::holds_alternative<typename Sum1<T1, T2, T4>::Inl1>(ab.v())) {
    const auto &[e0] = std::get<typename Sum1<T1, T2, T4>::Inl1>(ab.v());
    return f(std::type_identity<T4>{}, e0);
  } else {
    const auto &[f0] = std::get<typename Sum1<T1, T2, T4>::Inr1>(ab.v());
    return g(std::type_identity<T4>{}, f0);
  }
}
