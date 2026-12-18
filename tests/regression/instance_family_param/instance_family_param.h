#pragma once
/// @file
/// Crane bug: a type-class instance parametric over an event family
/// (`Instance Functor_box {E : Type -> Type} : Functor (box E)`) is emitted as
/// a non-template struct, and the family leaks as a bare placeholder `_`.
///
/// Observed: struct Functor_box { template \<typename *A0\> using F =
/// box\<*\<std::any\>, _A0\>; template \<typename _A0, typename _A1\> static
/// box\<_\<_A1\>, _A1\> fmap(std::function\<_A1(_A0)\> f, ...
/// static_assert(Functor\<Functor_box\>); Diagnostics: error: use of undeclared
/// identifier '_' error: static assertion failed Expected: something like
/// `template <typename E> struct Functor_box` with `F = box<E, _A0>`,
/// instantiated at the use (`box noE nat`).
///
/// This is ITree's `Functor (itree E)` / `Monad (itree E)` /
/// `MonadIter (itree E)` instances (ExtLib classes), which `interp`,
/// `ITree.map` and every `x <- t ;; k` under the Monad notation go through.
/// Reduced from Vellvm's vanilla-ITree extraction (the `Functor_itree` /
/// `Monad_itree` structs, e.g.
/// `template <typename _A0> using F = Itree<_<std::any>, _A0>;`) and from a
/// small ITree `interp` probe.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// `nat` is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in `nat` can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`.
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
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (const auto *s = std::get_if<S>(&cur->v())) {
      const auto &[n_] = *s;
      if (std::holds_alternative<O>(cur_m->v())) {
        return false;
      }
      const auto &[m_] = std::get<S>(cur_m->v());
      cur = n_.get();
      cur_m = m_.get();
    }
    if (std::holds_alternative<O>(cur_m->v())) {
      return true;
    }
    return false;
  }
};

template <typename I>
concept Functor = requires {
  typename I::template F<crane::obj>;
  {
    I::template fmap<crane::obj, crane::obj>(
        std::declval<crane::fn<crane::obj(crane::obj)>>(),
        std::declval<typename I::template F<crane::obj>>())
  } -> std::convertible_to<typename I::template F<crane::obj>>;
};

struct InstanceFamilyParam {
  template <Functor FunctorI, typename A, typename B, typename F>
  static typename FunctorI::template F<B>
  fmap(F &&x, typename FunctorI::template F<A> x0) {
    return FunctorI::template fmap<A, B>(x, std::move(x0));
  }

  template <typename E, typename A> struct box {
    // DATA
    A a;

    // ACCESSORS
    box<E, A> clone() const { return {a}; }

    template <typename U0, typename U1>
      requires crane_convertible<U1, const A &>
    operator box<U0, U1>() const {
      return {[&]() -> U1 {
        if constexpr (crane_convertible<U1, const A &>) {
          return crane_convert<U1>(a);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }

    // CREATORS
    static box<E, A> box0(A a) { return {std::move(a)}; }
  };

  template <typename E, typename A, typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const A &>
  static P box_rect(F &&box0, const box<E, A> &b0) {
    const auto &[a] = b0;
    return box0(a);
  }

  template <typename E, typename A, typename P, typename F>
  static P box_rec(F &&box0, const box<E, A> &b0) {
    return box_rect<E, A, P>(box0, b0);
  }

  template <typename T1> struct Functor_box {
    template <typename A0> using F = box<T1, A0>;

    template <typename A0, typename A1>
    static box<T1, A1> fmap(crane::fn<A1(A0)> f, box<T1, A0> b0) {
      auto &[a] = b0;
      return box<T1, A1>::box0(f(std::move(a)));
    }
  };

  struct noE {
    noE() = delete;
  };

  static inline const box<noE, Nat> b =
      Functor_box<noE>::template fmap<Nat, Nat>(
          [](const Nat &x) { return Nat::s(x); },
          box<noE, Nat>::box0(Nat::s(Nat::s(Nat::o()))));
  static inline const bool is_three = []() {
    const auto &_sv = b;
    const auto &[n] = _sv;
    return n.eqb(Nat::s(Nat::s(Nat::s(Nat::o()))));
  }();
};
