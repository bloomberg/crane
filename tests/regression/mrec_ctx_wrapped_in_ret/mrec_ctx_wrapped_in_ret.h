#pragma once
/// @file
/// ITree's own `Recursion.mrec`, which reaches C++ with defects stacked in one
/// call. `mrec ctx := fun R d => interp_mrec ctx (ctx _ d)`.
///
/// 1. Fixed: `ctx _ d` was passed to `interp_mrec` wrapped in `ret`.
/// 2. Fixed: the call named no type arguments for `mrec`'s undeducible result
/// index.
/// 3. Fixed 2026-11-24: `ctx`, methodified onto `CountE<ptr>`, was declared
/// returning `ITree<ptr>`: the method renumbering mapped the receiver's type
/// argument (the phantom index of `CountE`) onto the struct's first variable,
/// which is the promoted `ptr`, and the call dropped it as carried. The
/// receiver's arguments now land after the promoted parameters, a killed
/// phantom is the method's own variable on both sides, and the method value
/// writes its unsupplied index erased:
/// `_x0.template ctx<_tcI0, crane::obj>(false)`.
///
/// 4. Fixed: in `Recursion::mrec`, `ctx0(d)` -- the rank-2 parameter
/// `ctx : D ~> itree (D +' E)` applied at `R` -- was an `ITree<crane::obj>`
/// where `interp_mrec` takes `ITree<T3>`. `ctx` keeps its quantifier: the call
/// passes the index as a tag and returns the tree at it.
///
/// Reported by the Vellvm-side session at install \#18 (group F).

#include <atomic>
#include <concepts>
#include <crane_itree.h>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

using ptr = crane::obj;
template <typename I>
concept Params = requires {
  typename I::ptr;
} && (requires {
  {
    I::nullp()
  }
  -> std::convertible_to<typename I::ptr>;
} || requires {
  {
    I::nullp
  }
  -> std::convertible_to<typename I::ptr>;
});
struct Nat;

struct MrecCtxWrappedInRet {
  static std::shared_ptr<ITree<Nat>> run();
};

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
};

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`.
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  template <typename U0, typename U1>
  Sum(const Sum<U0, U1> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Sum<U0, U1>::Inl>(_other.v())) {
            const auto &[a0] = std::get<typename Sum<U0, U1>::Inl>(_other.v());
            return Inl{[&]() -> A {
              if constexpr (crane_convertible<A, const U0 &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] = std::get<typename Sum<U0, U1>::Inr>(_other.v());
            return Inr{[&]() -> B {
              if constexpr (crane_convertible<B, const U1 &>) {
                return crane_convert<B>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Recursion {
  /// Interpret an itree in the context of a mutually recursive definition
  /// (`ctx`).
  template <typename D, typename E, typename T, typename F>
  static std::shared_ptr<ITree<T>>
  interp_mrec(F &&ctx0, const std::shared_ptr<ITree<T>> &x);
  /// Unfold a mutually recursive definition into separate trees, resolving the
  /// mutual references.
  template <typename D, typename E, typename T, typename F>
  static std::shared_ptr<ITree<T>> mrec(F &&ctx0, crane::rebind_t<D, T> d);
};

/// Carries a promoted type, so it is a class template, as Vellvm's `CallE` is:
/// named as a type argument it needs its promoted arguments.
template <typename ptr> struct CountE {
  // DATA
  Nat a0;
  ptr a1;

  // ACCESSORS
  CountE<ptr> clone() const { return {a0, a1}; }

  template <typename U> operator CountE<U>() const { return {a0, a1}; }

  // CREATORS
  static CountE<ptr> count(Nat a0, ptr a1) {
    return {std::move(a0), std::move(a1)};
  }

  /// Takes a `bool` first; it is still made a member template of `CountE`, its
  /// receiver the event after the `bool`.
  template <Params ParamsI, typename T>
  std::shared_ptr<ITree<T>> ctx(bool) const;
};

template <Params ParamsI> std::shared_ptr<ITree<Nat>> run_mrec() {
  return Recursion::mrec<CountE<typename ParamsI::ptr>, crane::obj, Nat>(
      []<typename T>(std::type_identity<T>,
                     const CountE<typename ParamsI::ptr> &x) {
        return x.template ctx<ParamsI, T>(false);
      },
      CountE<typename ParamsI::ptr>::count(Nat::s(Nat::s(Nat::s(Nat::o()))),
                                           ParamsI::nullp()));
}

struct natParams {
  using ptr = Nat;

  static Nat nullp() { return Nat::o(); }
};

static_assert(Params<natParams>);

template <typename D, typename E, typename T, typename F>
std::shared_ptr<ITree<T>>
Recursion::interp_mrec(F &&ctx0, const std::shared_ptr<ITree<T>> &x) {
  return itree_iter(
      [=](const std::shared_ptr<ITree<T>> &t)
          -> std::shared_ptr<ITree<Sum<std::shared_ptr<ITree<T>>, T>>> {
        auto _cs = t->observe();
        if (std::holds_alternative<typename ITree<T>::Ret>(_cs)) {
          T r = std::get_if<typename ITree<T>::Ret>(&_cs)->value;
          return itree_ret(Sum<std::shared_ptr<ITree<T>>, T>::inr(std::move(r)));
        } else if (std::holds_alternative<typename ITree<T>::Tau>(_cs)) {
          auto t0 = std::get_if<typename ITree<T>::Tau>(&_cs)->next;
          return itree_ret(
              Sum<std::shared_ptr<ITree<T>>, T>::inl(std::move(t0)));
        } else {
          auto e0 = crane_event_as<Sum1<D, E, crane::obj>>(
              std::get_if<typename ITree<T>::Vis>(&_cs)->effect);
          auto k = std::get_if<typename ITree<T>::Vis>(&_cs)->cont;
          if (std::holds_alternative<typename std::decay_t<decltype(e0)>::Inl1>(
                  e0.v())) {
            const auto &d =
                std::get<typename std::decay_t<decltype(e0)>::Inl1>(e0.v()).a0;
            auto value = ctx0(std::type_identity<crane::obj>{}, d);
            return itree_ret(Sum<std::shared_ptr<ITree<T>>, T>::inl(
                itree_bind(std::move(value), std::move(k))));
          } else {
            const auto &e =
                std::get<typename std::decay_t<decltype(e0)>::Inr1>(e0.v()).a0;
            return itree_vis(e, [=, k = std::move(k)](const auto &x0) {
              return itree_ret(Sum<std::shared_ptr<ITree<T>>, T>::inl(
                  crane_call_erased(k, x0)));
            });
          }
        }
      },
      x);
}

template <typename D, typename E, typename T, typename F>
std::shared_ptr<ITree<T>> Recursion::mrec(F &&ctx0, crane::rebind_t<D, T> d) {
  return interp_mrec<D, E, T>(ctx0,
                              ctx0(std::type_identity<T>{}, std::move(d)));
}

template <typename ptr>
template <Params ParamsI, typename T> std::shared_ptr<ITree<T>>
CountE<ptr>::ctx(bool) const {
  const auto &[n0, p] = *this;
  if (std::holds_alternative<typename Nat::O>(n0.v())) {
    return itree_ret([]() -> T {
      if constexpr (crane_convertible<T, const Nat &>) {
        return crane_convert<T>(Nat::o());
      } else {
        throw std::logic_error("unreachable: impossible dependent match branch");
      }
    }());
  }
  const auto &[n] = std::get<typename Nat::S>(n0.v());
  return itree_trigger(sum1_inl(CountE<ptr>::count(*n, p)));
}
