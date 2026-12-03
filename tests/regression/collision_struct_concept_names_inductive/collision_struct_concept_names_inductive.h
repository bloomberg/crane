#pragma once
/// @file
/// The child module `List` collides with the `List` struct the standard
/// library's `list` is written as, so everything this file declares is written
/// inside the struct `CollisionStructConceptNamesInductive`, and `Keyed`'s
/// concept at the top of the file. The concept names `key`, a type alias, and
/// `color`, an inductive written as an enum, both members of the struct, so
/// neither was declared where the concept is. Each moves out ahead of the
/// concept and leaves a member alias behind, through which the struct still
/// names it: both are spelled bare, wherever they are. An inductive written as
/// a struct is spelled qualified by the struct, and does not move (wip
/// collision_struct_concept_names_struct).

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <utility>
#include <variant>

struct Nat;
using key = Nat;
enum class Color { RED, BLUE };
template <typename I, typename A>
concept Keyed = requires {
  { I::key_of(std::declval<A>()) } -> std::convertible_to<key>;
  { I::color_of(std::declval<A>()) } -> std::convertible_to<Color>;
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

struct PeanoNat {
  static bool eqb(const Nat &n, const Nat &m);
};

struct CollisionStructConceptNamesInductive {
  using key = ::key;
  using Color = ::Color;
  static Nat first(const List<Nat> &l);

  struct keyed_nat {
    static key key_of(Nat n) { return n; }

    static Color color_of(Nat) { return Color::BLUE; }
  };

  static_assert(Keyed<keyed_nat, Nat>);

  template <typename KeyedI, typename A>
    requires Keyed<KeyedI, A>
  static bool same(const A &x, const A &y) {
    return PeanoNat::eqb(
        KeyedI::key_of(x),
        first(List<Nat>::cons(KeyedI::key_of(y), List<Nat>::nil())));
  }

  static inline const bool check =
      CollisionStructConceptNamesInductive::same<keyed_nat, Nat>(
          Nat::s(Nat::s(Nat::s(Nat::o()))), Nat::s(Nat::s(Nat::s(Nat::o()))));
  static inline const bool blue = []() {
    switch (CollisionStructConceptNamesInductive::keyed_nat::color_of(
                Nat::s(Nat::s(Nat::s(Nat::o()))))) {
    case Color::RED: {
      return false;
    }
    case Color::BLUE: {
      return true;
    }
    default:
      std::unreachable();
    }
  }();
};
