#pragma once
/// @file
/// An erased event family reached only through a *phantom alias template* is
/// dropped from the enclosing definition's head while the signature still
/// spells it, and the alias itself is emitted higher-kinded.
///
/// Three distinct defects, all from the same definition:
///
/// 1. `defined_intrinsics` is emitted as
///
/// template \<Params _tcI0\> intrinsic_definitions\<T1\> defined_intrinsics().
///
/// -- the return type names `T1` but the head never declares it:
///
/// error: use of undeclared identifier 'T1'.
///
/// The call site does pass it, `defined_intrinsics<_tcI0, FailE>()`, so the
/// head is one parameter short of the call.
///
/// 2. The alias `intrinsic_definitions` is declared higher-kinded,
///
/// template \<template \<typename\> class e\> using intrinsic_definitions =
/// List\<std::pair\<Nat, semantic_function\<e\>\>\>;
///
/// yet every use passes a plain type (`intrinsic_definitions<FailE>`).
/// `semantic_function` right above it gets the correct
/// `template <typename e = void>`, so the two aliases disagree about the kind
/// of the same Rocq parameter.
///
/// 3. `one` declares `template <Params _tcI0, typename T1>` but is called as
/// `one<_tcI0>()`, dropping the event argument.
///
/// Both aliases are phantom in `E`: it occurs only under `itree`, which the
/// reified backend erases, so neither expansion mentions it.
///
/// Seen in Vellvm at `vellvm_bench.h:11452` (declaration) and `:15662`
/// (definition), from `src/rocq/Semantics/IntrinsicsDefinitions.v:380`:
///
/// Definition semantic_function := list dvalue -\> option ptr -\> itree E
/// (dvalue + dvalue).
///
/// Related to `monad_itree_targ_unbound`, which loses the event from the head
/// the same way but reaches it through a higher-kinded monad slot rather than
/// through an alias.

#include <atomic>
#include <concepts>
#include <crane_itree.h>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
template <typename I>
concept Params = requires {
  { I::width() } -> std::convertible_to<Nat>;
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
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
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
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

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

enum class FailE { THROW };
template <typename E = void>
using semantic_function = crane::fn<std::shared_ptr<ITree<Nat>>(List<Nat>)>;
template <typename E = void>
using intrinsic_definitions = List<std::pair<Nat, semantic_function<E>>>;

template <Params ParamsI, typename E = void>
semantic_function<crane::obj> one() {
  return [=](List<Nat>) { return itree_ret(ParamsI::width()); };
}

template <Params ParamsI, typename E = void>
intrinsic_definitions<crane::obj> defined_intrinsics() {
  return List<std::pair<Nat,
                        crane::fn<std::shared_ptr<ITree<Nat>>(List<Nat>)>>>::cons(
      std::make_pair(Nat::o(), one<ParamsI, crane::obj>()),
      List<std::pair<Nat,
                     crane::fn<std::shared_ptr<ITree<Nat>>(List<Nat>)>>>::nil());
}

struct Qs {
  template <Params ParamsI>
  static constexpr intrinsic_definitions<FailE> use() {
    return defined_intrinsics<ParamsI, FailE>();
  }
};
