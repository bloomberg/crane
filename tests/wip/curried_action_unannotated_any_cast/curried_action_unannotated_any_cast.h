#pragma once
/// @file
/// Crane bug (from qedb, Parser/Symbols.v `at_type`; Crane 78af7e97e):
/// Expected: extracts, compiles, `result` is true. Actual: see the .t.cpp's
/// report. An action is written against the type-level fixpoint `curried ys R`
/// (one argument per symbol of `ys`, each of a type computed from the symbol)
/// and stored, through `uncurry`, in a sigma entry keyed by `ys`. qedb
/// elaborates every action under `@id T f` with `T` computed by `simpl`
/// (`at_type`); without that, `uncurry`'s cast of an action to
/// `crane::fn<crane::obj(crane::obj)>` throws std::bad_any_cast on every
/// statement. Here: `e1`'s action is extracted as
/// `crane_erase_fn([](const Nat &, const Nat &) {...})`, a two-argument typed
/// lambda, and `uncurry` reads it with
/// `crane::any_cast<crane::fn<crane::obj(crane::obj)>>`: the test aborts with
/// std::bad_any_cast.

#include "crane_fn.h"
#include <atomic>
#include <functional>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

/// `unit` is a singleton datatype with sole inhabitant `tt`.
enum class Unit { TT };
/// `bool_` is the datatype of the boolean values `true` and `false`.
enum class Bool_ { TRUE_, FALSE_ };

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

  Bool_ eqb(const Nat &m) const {
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (const auto *s = std::get_if<S>(&cur->v())) {
      const auto &[n_] = *s;
      if (std::holds_alternative<O>(cur_m->v())) {
        return Bool_::FALSE_;
      }
      const auto &[m_] = std::get<S>(cur_m->v());
      cur = n_.get();
      cur_m = m_.get();
    }
    if (std::holds_alternative<O>(cur_m->v())) {
      return Bool_::TRUE_;
    }
    return Bool_::FALSE_;
  }

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *cur = this;
    while (const auto *s = std::get_if<S>(&cur->v())) {
      const auto &[p] = *s;
      auto _cell = S(nullptr);
      Nat &_node = _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                          : _root.emplace(std::move(_cell));
      _write = &std::get<S>(_node.v_mut()).a0;
      cur = p.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

/// `prod A B`, written `A * B`, is the product of `A` and `B`; the pair
/// `pair A B a b` of `a` and `b` is abbreviated `(a,b)`.
template <typename A, typename B> struct Prod {
  // DATA
  A a0;
  B a1;

  // ACCESSORS
  Prod<A, B> clone() const { return {a0, a1}; }

  template <typename U0, typename U1> operator Prod<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const B &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static Prod<A, B> pair(A a0, B a1) { return {std::move(a0), std::move(a1)}; }

  A fst() const {
    const auto &[x, _] = *this;
    return x;
  }

  B snd() const {
    const auto &[_, y] = *this;
    return y;
  }
};

/// Polymorphic lists and some operations.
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

  template <typename U>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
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
};

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename U0, typename U1> operator SigT<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const P &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }
};

struct CurriedActionUnannotatedAnyCast {
  enum class Sym { TNAT, TBOOL };

  template <typename P> static P sym_rect(P tNat, P tBool, Sym s) {
    switch (s) {
    case Sym::TNAT: {
      return tNat;
    }
    case Sym::TBOOL: {
      return tBool;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P sym_rec(P tNat, P tBool, Sym s) {
    return sym_rect<P>(std::move(tNat), std::move(tBool), s);
  }

  using plain = crane::obj;
  template <typename R = void> using curried = crane::obj;
  using tuple = crane::obj;

  template <typename R>
  static R uncurry(const List<Sym> &ys, curried<R> r, tuple x) {
    if (std::holds_alternative<List<Sym>::Nil>(ys.v())) {
      return crane_any_cast<R>(std::move(r));
    }
    const auto &[_, ys_] = std::get<List<Sym>::Cons>(ys.v());
    return uncurry<R>(*ys_, crane::any_cast<crane::fn<crane::obj(crane::obj)>>(
                                std::move(r))(
                                crane::any_cast<Prod<plain, crane::obj>>(
                                    crane_any_cast<Prod<plain, crane::obj>>(x))
                                    .fst()),
                      crane::any_cast<Prod<plain, crane::obj>>(
                          crane_any_cast<Prod<plain, crane::obj>>(x))
                          .snd());
  }

  using entry = SigT<List<Sym>, crane::fn<Nat(tuple)>>;
  static entry rule(List<Sym> ys, curried<Nat> f);
  /// Written without a type annotation, as qedb's grammar actions are.
  static inline const entry e1 = rule(
      List<Sym>::cons(Sym::TNAT, List<Sym>::cons(Sym::TNAT, List<Sym>::nil())),
      crane_erase_fn(
          [](const Nat &_x0, const Nat &_x1) { return _x0.add(_x1); }));
  static Nat run(const SigT<List<Sym>, crane::fn<Nat(crane::obj)>> &e);
  static inline const Bool_ result =
      run(e1).eqb(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))));
};
