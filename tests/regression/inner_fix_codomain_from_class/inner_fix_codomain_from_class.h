#pragma once
/// @file
/// An unannotated `let`-bound inner `fix` whose every branch returns through a
/// {e monad class method} rather than a concrete constructor.  Nothing in the
/// body pins the codomain: mret has type `forall A, A -> M A` for the class
/// variable `M`, so the branch types say only "the carrier, at `list dv`", and
/// the codomain of the `fix` is left as a type variable of its own.
///
/// Here that variable reaches the lifted helper's template head, where it is
/// undeducible --- it occurs in none of the helper's parameters, only as the
/// {e return type} of the lambda the helper returns:
///
/// {v
/// template \<Params _tcI0, typename T2\>
/// auto _collect_go_all(const std::optional\<Nat\> pad) {
/// auto go_impl = `=`(auto \&_self_go, auto m, List\<dv\<...\>\> ys) mutable
/// -\> T2 {
/// ...
/// _collect_go_all\<_tcI0\>(std::optional\<Nat\>())(n, xs); // cannot infer T2
/// v}
///
/// `generalize_lambda_only_tparams` declines it correctly, as it moves lambda
/// {e binders} and this is a return type --- but the principle is the same one:
/// the polymorphism belongs to the lambda, and a lambda return type that is
/// undeducible from outside is one C++ can deduce for itself if simply left
/// unwritten.
///
/// The same undetermined codomain is behind Vellvm h:40291,
/// <tt>MemoryBytes\.memory_bytes_to_dvalue</tt>, where the inner `fix` calls
/// the
/// enclosing `Fixpoint` and so stays inline instead of being lifted.  There the
/// hole is not left open but {e filled}, with the enclosing class instance:
///
/// {v
/// std::function\<typename _tcI0::IPTR(std::optional\<N\>, ...)\>
/// list_memory_bytes_to_dvalue = `=`(...) mutable {
/// auto go_impl = `&`(...) -\> typename _tcI0::IPTR {
/// return ::EOU_monad::template ret\<List::list\<Dvalue\<...\>\>\>(...);
/// v}
///
/// One cause, two fillings, decided by whether the `fix` was lifted.  The
/// neighbouring case that returns via a concrete constructor is correct and is
/// pinned by `tests/regression/inline_inner_fix_writes_instance`: going through
/// the class is what loses the codomain.
///
/// {b What is known so far, so it is not re-derived.}
///
/// - The hole is at the ML level, not the C++ one.  The let-binding's ML type
/// is a chain of instantiated `Tmeta` cells ending at a genuinely {e free}
/// type variable.  The carrier is a type {e field} of the monad class, which
/// MiniML cannot express, so it erases to a free variable and there is
/// nothing left in the ML type to recover it from.  Any repair has to come
/// from the dictionary, not from `t`.
///
/// - Extending `generalize_lambda_only_tparams` to release a lambda's return
/// {e annotation} --- deleting it rather than replacing it, so C++ deduces
/// from the body, which does spell the type --- is the right shape and is
/// {e not} sufficient on its own.  `T2` is additionally pinned by an
/// occurrence in the type-argument list of the mret call, which the printer
/// then truncates away.  So the analysis declines on an occurrence that never
/// reaches the text.  Deciding that correctly means asking the same question
/// the printer asks about which prefix it writes, and that is printer-side
/// knowledge the lift does not currently have.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
template <typename A> struct List;
template <typename X> struct EOU;
struct EOU_monad;
using iptr = crane::obj;
using ptr = crane::obj;
template <typename I>
concept IPtr = requires {
  typename I::iptr;
} && (requires {
  {
    I::zero_iptr()
  }
  -> std::convertible_to<typename I::iptr>;
} || requires {
  {
    I::zero_iptr
  }
  -> std::convertible_to<typename I::iptr>;
});
template <typename I>
concept Ptr = requires {
  typename I::ptr;
} && (requires {
  {
    I::zero_ptr()
  }
  -> std::convertible_to<typename I::ptr>;
} || requires {
  {
    I::zero_ptr
  }
  -> std::convertible_to<typename I::ptr>;
});
/// Both fields are themselves instances, as Params is in Vellvm.
///
/// {b An earlier version of this comment said IPTR "is the one Crane writes;
/// it is the last field, and that is worth keeping in view".}  That was
/// speculation about the Vellvm artifact, not a measurement of this test, and
/// read as a measurement it contradicts the filler rule.  It is wrong twice
/// over.  This test emits {e no} bare `typename _tcI0::IPTR` at all --- all 29
/// occurrences of each field here are legitimate `::iptr` and `::ptr`
/// projections --- because its inner `fix` is {e lifted}, so the hole escapes
/// as an undeducible template parameter instead of being filled.  There is
/// nothing to fill and so nothing to be positional about.  And in Vellvm's own
/// Params, IPTR is the {e first} field, not the last.
///
/// The filler, where one exists, is the first Type-valued or instance field of
/// the enclosing class in declaration order; see
/// `tests/wip/bind_continuation_binder_from_class_field`.
template <typename I>
concept Params = requires {
  typename I::PTR;
  typename I::IPTR;
};
/// A monad class, as Vellvm reaches `ret` through `ExtLib`'s.
template <typename I>
concept MyMonad = requires {
  typename I::template M<crane::obj>;
  {
    I::template mret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
  {
    I::template mbind<crane::obj, crane::obj>(std::declval<
        typename I::template M<crane::obj>>(),
                                              std::declval<crane::fn<
                                                  typename I::template M<
                                                      crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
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

/// Polymorphic lists and some operations
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
          }
        }()) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// @tparam _tcI0 instance of class MyMonad
template <MyMonad _tcI0, typename T2>
typename _tcI0::template M<T2> mret(const T2 &x) {
  return _tcI0::template mret<T2>(x);
}

/// @tparam _tcI0 instance of class MyMonad
template <MyMonad _tcI0, typename T2, typename T3, typename F1>
typename _tcI0::template M<T3> mbind(typename _tcI0::template M<T2> x,
                                     F1 &&x0) {
  return _tcI0::template mbind<T2, T3>(std::move(x), x0);
}

template <typename X> struct EOU {
  // TYPES
  struct Eou_err {};

  struct Eou_ret {
    X a0;
  };

  using variant_t = std::variant<Eou_err, Eou_ret>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  EOU() {}

  explicit EOU(Eou_err _v) : v_(_v) {}

  explicit EOU(Eou_ret _v) : v_(std::move(_v)) {}

  template <typename CraneU>
  EOU(const EOU<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename EOU<CraneU>::Eou_err>(_other.v())) {
            return Eou_err{};
          } else {
            const auto &[a0] =
                std::get<typename EOU<CraneU>::Eou_ret>(_other.v());
            return Eou_ret{[&]() -> X {
              if constexpr (crane_convertible<X, const CraneU &>) {
                return crane_convert<X>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static EOU<X> eou_err() { return EOU<X>(Eou_err{}); }

  static EOU<X> eou_ret(X a0) { return EOU<X>(Eou_ret{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct EOU_monad {
  template <typename CraneA0> using M = EOU<CraneA0>;

  template <typename CraneA0> static EOU<CraneA0> mret(CraneA0 x) {
    return EOU<CraneA0>::eou_ret(std::move(x));
  }

  template <typename CraneA0, typename CraneA1>
  static EOU<CraneA1> mbind(EOU<CraneA0> c,
                            crane::fn<EOU<CraneA1>(CraneA0)> k) {
    if (std::holds_alternative<typename EOU<CraneA0>::Eou_err>(c.v_mut())) {
      return EOU<CraneA1>::eou_err();
    } else {
      auto &[a0] = std::get<typename EOU<CraneA0>::Eou_ret>(c.v_mut());
      return k(std::move(a0));
    }
  }
};

static_assert(MyMonad<EOU_monad>);
template <typename ptr, typename iptr> using dv = std::pair<ptr, iptr>;

/// @tparam _tcI0 instance of class Params
template <Params _tcI0>
EOU<dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>
collect(const Nat &n, const List<std::pair<typename _tcI0::PTR::ptr,
                                           typename _tcI0::IPTR::iptr>> &xs) {
  crane::fn<EOU<List<dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>>(
      std::optional<Nat>, Nat,
      List<dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>)> go_all =
      [](std::optional<Nat> pad, const Nat &x,
         const List<dv<typename _tcI0::PTR::ptr,
                       typename _tcI0::IPTR::iptr>> &x0) {
        auto go_impl = [&](auto &_self_go, const Nat &m,
                           const List<dv<typename _tcI0::PTR::ptr,
                                         typename _tcI0::IPTR::iptr>> &ys)
            -> EOU<List<dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>> {
          if (std::holds_alternative<typename List<
                  dv<typename _tcI0::PTR::ptr,
                     typename _tcI0::IPTR::iptr>>::Nil>(ys.v())) {
            return EOU_monad::template mret<
                List<dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>>(
                List<dv<typename _tcI0::PTR::ptr,
                        typename _tcI0::IPTR::iptr>>::nil());
          } else {
            const auto &[a0, a1] = std::get<typename List<
                dv<typename _tcI0::PTR::ptr,
                   typename _tcI0::IPTR::iptr>>::Cons>(ys.v());
            const List<dv<typename _tcI0::PTR::ptr,
                          typename _tcI0::IPTR::iptr>> &a1_value = *a1;
            return EOU_monad::template mbind<
                List<dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>,
                List<dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>>(
                _self_go(_self_go, m, a1_value),
                [=, a0 = a0](
                    const List<std::pair<typename _tcI0::PTR::ptr,
                                         typename _tcI0::IPTR::iptr>> &rest)
                    -> EOU<List<dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>> {
                  if (pad.has_value()) {
                    const Nat &_x = *pad;
                    return EOU_monad::template mret<List<dv<
                        typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>>(
                        List<dv<typename _tcI0::PTR::ptr,
                                typename _tcI0::IPTR::iptr>>::cons(a0, rest));
                  } else {
                    return EOU_monad::template mret<List<dv<
                        typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>>(
                        rest);
                  }
                });
          }
        };
        auto go = [&](const Nat &m,
                      const List<dv<typename _tcI0::PTR::ptr,
                                    typename _tcI0::IPTR::iptr>> &ys)
            -> EOU<List<dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>> {
          return go_impl(go_impl, m, ys);
        };
        return go(x, x0);
      };
  if (std::holds_alternative<typename List<
          std::pair<typename _tcI0::PTR::ptr,
                    typename _tcI0::IPTR::iptr>>::Nil>(xs.v())) {
    return EOU<dv<typename _tcI0::PTR::ptr,
                  typename _tcI0::IPTR::iptr>>::eou_err();
  } else {
    const auto &[a0, a1] = std::get<typename List<
        std::pair<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>::Cons>(
        xs.v());
    if (std::holds_alternative<typename Nat::O>(n.v())) {
      auto &&_sv1 = go_all(std::optional<Nat>(), n, xs);
      if (std::holds_alternative<typename EOU<
              List<dv<typename _tcI0::PTR::ptr,
                      typename _tcI0::IPTR::iptr>>>::Eou_err>(_sv1.v())) {
        return EOU_monad::template mret<
            dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>(a0);
      } else {
        const auto &[a01] = std::get<typename EOU<
            List<dv<typename _tcI0::PTR::ptr,
                    typename _tcI0::IPTR::iptr>>>::Eou_ret>(_sv1.v());
        if (std::holds_alternative<typename List<
                dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>::Nil>(
                a01.v())) {
          return EOU_monad::template mret<
              dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>(a0);
        } else {
          const auto &[a02, _] = std::get<typename List<
              dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>::Cons>(
              a01.v());
          return EOU_monad::template mret<
              dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>(a02);
        }
      }
    } else {
      const auto &[a00] = std::get<typename Nat::S>(n.v());
      return collect<_tcI0>(*a00, *a1);
    }
  }
}

struct InnerFixCodomainFromClass {
  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0>
  static EOU<dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr>>
  use(const dv<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr> &x) {
    return collect<_tcI0>(
        Nat::o(), List<std::pair<typename _tcI0::PTR::ptr,
                                 typename _tcI0::IPTR::iptr>>::cons(
                      x, List<std::pair<typename _tcI0::PTR::ptr,
                                        typename _tcI0::IPTR::iptr>>::nil()));
  }
};
