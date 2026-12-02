#pragma once
/// @file
/// A `bind` continuation's binder, in a body generic in its monad, is typed at
/// the element the monadic argument carries, not at the monad.
///
/// `map_monad_acc` is Vellvm's `ListUtil.map_monad_acc`, in a section over a
/// monad `m`. Nothing names the type of `b` or of the accumulator but `bind`'s
/// instantiation: `bind : m A -> (A -> m B) -> m B` applied to `f a : m T`.
/// Extraction instantiates `bind`'s `m` with a metavariable, and `m A` stands
/// for an unknown of its own while the head is unsolved; the dictionary never
/// names the carrier, so the unknown was unified with `m T` and `A` was left
/// open. The local fixpoint's variables are then minted from 1
/// ({!Core_passes.Local_types}), where the declaration's own variable 1 is `m`:
/// the accumulator was a `List<typename _tcI0::m>`. Reading `m A` unified with
/// `m T` as `A = T` gives it `List<T3>`.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename I>
concept Monad = requires {
  typename I::template m<crane::obj>;
  {
    I::template ret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
  {
    I::template bind<crane::obj, crane::obj>(
        std::declval<typename I::template m<crane::obj>>(),
        std::declval<crane::fn<typename I::template m<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
};

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in nat can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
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

  bool even() const {
    // Tail recursion as a loop.
    const Nat *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        return true;
      } else {
        const auto &[n0] = std::get<Nat::S>(_sv.v());
        auto &&_sv0 = *n0;
        if (std::holds_alternative<Nat::O>(_sv0.v())) {
          return false;
        } else {
          const auto &[n_] = std::get<Nat::S>(_sv0.v());
          cur = n_.get();
        }
      }
    }
  }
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
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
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

  /// An alternative tail-recursive definition for reverse
  List<A> rev_append(List<A> l_) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    List<A> cur_l_ = std::move(l_);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_l_;
      } else {
        const auto &[a, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_l_ = List<A>::cons(a, std::move(cur_l_));
      }
    }
  }
};

struct Monad0 {
  template <Monad MonadI, typename T>
  static typename MonadI::template m<T> ret(const T &x);
  template <Monad MonadI, typename T, typename U, typename F1>
  static typename MonadI::template m<U> bind(typename MonadI::template m<T> x,
                                             F1 &&x0);
};

template <typename A> struct EOU {
  // TYPES
  struct Ok {
    A a0;
  };

  struct Err {
    Nat a0;
  };

  using variant_t = std::variant<Ok, Err>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  EOU() {}

  explicit EOU(Ok _v) : v_(std::move(_v)) {}

  explicit EOU(Err _v) : v_(std::move(_v)) {}

  template <typename CraneU>
  EOU(const EOU<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename EOU<CraneU>::Ok>(_other.v())) {
            const auto &[a0] = std::get<typename EOU<CraneU>::Ok>(_other.v());
            return Ok{[&]() -> A {
              if constexpr (crane_convertible<A, const CraneU &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] = std::get<typename EOU<CraneU>::Err>(_other.v());
            return Err{a0};
          }
        }()) {}

  static EOU<A> ok(A a0) { return EOU<A>(Ok{std::move(a0)}); }

  static EOU<A> err(Nat a0) { return EOU<A>(Err{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct EOU_monad {
  template <typename CraneA0> using m = EOU<CraneA0>;

  template <typename CraneA0> static EOU<CraneA0> ret(CraneA0 a) {
    return EOU<CraneA0>::ok(std::move(a));
  }

  template <typename CraneA0, typename CraneA1>
  static EOU<CraneA1> bind(EOU<CraneA0> m, crane::fn<EOU<CraneA1>(CraneA0)> k) {
    if (std::holds_alternative<typename EOU<CraneA0>::Ok>(m.v_mut())) {
      auto &[a] = std::get<typename EOU<CraneA0>::Ok>(m.v_mut());
      return k(std::move(a));
    } else {
      auto &[c] = std::get<typename EOU<CraneA0>::Err>(m.v_mut());
      return EOU<CraneA1>::err(std::move(c));
    }
  }
};

static_assert(Monad<EOU_monad>);

struct BindContinuationMonadElement {
  template <Monad MonadI, typename A, typename B, typename F0>
    requires std::is_invocable_r_v<typename MonadI::template m<B>, const F0 &,
                                   A &&>
  static typename MonadI::template m<List<B>> map_monad_acc(F0 &&f,
                                                            const List<A> &l) {
    auto loop_impl = [=](auto &_self_loop, List<B> acc,
                         List<A> l0) -> typename MonadI::template m<List<B>> {
      if (std::holds_alternative<typename List<A>::Nil>(l0.v_mut())) {
        return MonadI::template ret<List<B>>(acc.rev_append(List<B>::nil()));
      } else {
        auto &[a, l_] = std::get<typename List<A>::Cons>(l0.v_mut());
        const List<A> &l_value_ = *l_;
        return MonadI::template bind<B, List<B>>(
            f(std::move(a)),
            [=, l_value_ = l_value_, acc = std::move(acc)](const B &b) {
              return _self_loop(_self_loop, List<B>::cons(b, acc), l_value_);
            });
      }
    };
    auto loop = [=, loop_impl = std::move(loop_impl)](List<B> acc,
                                                      List<A> l0)
        -> typename MonadI::template m<List<B>> {
      return loop_impl(loop_impl, std::move(acc), std::move(l0));
    };
    return loop(List<B>::nil(), l);
  }

  static inline const EOU<List<bool>> run = map_monad_acc<EOU_monad, Nat, bool>(
      [](const Nat &n) { return EOU<bool>::ok(n.even()); },
      List<Nat>::cons(
          Nat::s(Nat::o()),
          List<Nat>::cons(Nat::s(Nat::s(Nat::o())), List<Nat>::nil())));
};

template <Monad MonadI, typename T>
typename MonadI::template m<T> Monad0::ret(const T &x) {
  return MonadI::template ret<T>(x);
}

template <Monad MonadI, typename T, typename U, typename F1>
typename MonadI::template m<U> Monad0::bind(typename MonadI::template m<T> x,
                                            F1 &&x0) {
  return MonadI::template bind<T, U>(std::move(x), x0);
}
