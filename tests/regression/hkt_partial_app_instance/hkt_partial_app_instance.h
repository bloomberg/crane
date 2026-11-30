#pragma once
/// @file

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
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

/// An instance at a partially applied type constructor.  The instance's member
/// alias is emitted at the constructor's full arity
/// (`template <typename _A0, typename _A1> using F = std::pair<_A0,_A1>`)
/// rather
/// than at the arity the class demands, so `F<T>` does not resolve.

template <typename I>
concept Fn = requires {
  typename I::template F<crane::obj>;
  {
    I::template fm<crane::obj, crane::obj>(
        std::declval<crane::fn<crane::obj(crane::obj)>>(),
        std::declval<typename I::template F<crane::obj>>())
  } -> std::convertible_to<typename I::template F<crane::obj>>;
};

struct HktPartialAppInstance {
  /// @tparam _tcI0 instance of class Fn
  template <Fn _tcI0, typename T2, typename T3, typename F0>
  static typename _tcI0::template F<T3> fm(F0 &&x,
                                           typename _tcI0::template F<T2> x0) {
    return _tcI0::template fm<T2, T3>(x, std::move(x0));
  }

  template <typename T1> struct pf {
    template <typename CraneA0> using F = std::pair<T1, CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static std::pair<T1, CraneA1> fm(crane::fn<CraneA1(CraneA0)> f,
                                     std::pair<T1, CraneA0> p) {
      return std::make_pair(std::move(p.first), f(std::move(p.second)));
    }
  };

  static inline const std::pair<bool, Nat> ex = pf<bool>::template fm<Nat, Nat>(
      [](const Nat &x) { return Nat::s(x); },
      std::make_pair(true, Nat::s(Nat::o())));
};
